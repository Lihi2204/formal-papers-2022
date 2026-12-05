module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Automated Counting and Statistical Analysis of Labeled Trees with Degree Restrictions",
   arXiv:2201.07326, https://arxiv.org/abs/2201.07326. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Set.Card
public import TauCeti.RingTheory.PowerSeries.DFinite.Basic

import PaperLib.Combinatorics.Analytic.ImplicitTreeSeries
import PaperLib.Combinatorics.Graph.PruferCode
import PaperLib.Combinatorics.LabeledTree.Cayley
import PaperLib.RingTheory.PowerSeries.DFinite
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Degree-Restricted Labeled Tree Enumeration, P-Recursiveness, and Forbidden-Degree Sums

This module formalizes the exact enumerative results of Shalosh B. Ekhad and Doron Zeilberger,
*Automated Counting and Statistical Analysis of Labeled Trees with Degree Restrictions*
(`arXiv:2201.07326v2`), under standard Lean axioms:

1. **Canonical labeled tree carriers (`Fin n`)**: `labeledTreeSet`, `degreeRestrictedTreeSet`,
   `degreeRestrictedTreeCount`, `degreeAvoidingTreeSet`, `degreeAvoidingTreeCount`, the bridge
   between degree avoidance and degree restriction on `2 ≤ n`, Cayley's `n ^ (n - 2)` formula,
   and vanishing when `1 ∉ P`.
2. **Multivariate weight-enumerator and Important Theorem**: `treeWeight`,
   `weightedDegreeSeries`, the multivariate weight-enumerator generating-function formula over
   arbitrary commutative `ℚ`-algebras (including `MvPolynomial ℕ ℚ`), `degreePowerSeries`, and
   the Important Theorem expressing `degreeRestrictedTreeCount P n` for arbitrary (finite or
   infinite) `P : Set ℕ` and `2 ≤ n` as `(n - 2)! * [X ^ (n - 2)] (degreePowerSeries R P ^ n)`.
3. **Finite degree sets and P-recursive linear recurrences**: when `P : Set ℕ` is finite,
   `degreePowerSeries ℚ P` is the coercion of a polynomial, the associated implicit tree series
   `T` is algebraic over `ℚ[X]`, `T ^ 2` is D-finite by Stanley's theorem, and
   `degreeRestrictedTreeCount P` satisfies a nontrivial linear recurrence with polynomial
   coefficients over `ℚ` (making its ordinary generating series D-finite).
4. **Forbidden degree sets and closed-form sums**: generating-function formulas for arbitrary
   forbidden sets `F` and singletons `{r}`, closed-form single, double, and triple sums for one,
   two, and three forbidden degrees, and concrete counterexamples on `Fin 3` and `Fin 4`
   documenting the exponent/index shift in the paper's displayed singleton sum.
5. **Univariate degree-count probability generating function and moments**: `degreeCountPGF`,
   its exponential-power generating-function representation, and recovery of all raw moments via
   iterated Euler differentiation `x ↦ x * deriv f x` at `1`.
6. **Concrete small-`n` benchmarks**: exact evaluations on `Fin 2`, `Fin 3`, and `Fin 4`
   (including labeled paths and stars).

## Main declarations

- `Papers.arxiv_2201_07326.labeledTreeSet`,
  `Papers.arxiv_2201_07326.degreeRestrictedTreeSet`,
  `Papers.arxiv_2201_07326.degreeRestrictedTreeCount`,
  `Papers.arxiv_2201_07326.degreeAvoidingTreeSet`,
  `Papers.arxiv_2201_07326.degreeAvoidingTreeCount`
- `Papers.arxiv_2201_07326.ncard_labeledTreeSet`,
  `Papers.arxiv_2201_07326.degreeRestrictedTreeCount_pos_eq_pow`,
  `Papers.arxiv_2201_07326.degreeRestrictedTreeCount_eq_zero_of_one_notMem`
- `Papers.arxiv_2201_07326.treeWeight`,
  `Papers.arxiv_2201_07326.weightedDegreeSeries`,
  `Papers.arxiv_2201_07326.finsum_treeWeight_eq_factorial_smul_coeff`,
  `Papers.arxiv_2201_07326.degreePowerSeries`,
  `Papers.arxiv_2201_07326.degreeRestrictedTreeCount_eq_factorial_mul_coeff`
- `Papers.arxiv_2201_07326.exists_polynomial_recurrence_degreeRestrictedTreeCount`,
  `Papers.arxiv_2201_07326.exists_pRecursive_degreeRestrictedTreeCount`,
  `Papers.arxiv_2201_07326.isDFinite_degreeRestrictedTreeCount`
- `Papers.arxiv_2201_07326.degreeAvoidingTreeCount_eq_factorial_mul_coeff_exp_sub`,
  `Papers.arxiv_2201_07326.degreeAvoidingTreeCount_singleton_eq_factorial_mul_coeff`,
  `Papers.arxiv_2201_07326.degreeAvoidingTreeCount_singleton_eq_sum`,
  `Papers.arxiv_2201_07326.degreeAvoidingTreeCount_pair_eq_sum`,
  `Papers.arxiv_2201_07326.degreeAvoidingTreeCount_triple_eq_sum`
- `Papers.arxiv_2201_07326.degreeCountPGF`,
  `Papers.arxiv_2201_07326.degreeCountPGF_eq_factorial_div_pow_mul_coeff`,
  `Papers.arxiv_2201_07326.deriv_degreeCountPGF_one`,
  `Papers.arxiv_2201_07326.iterate_mul_deriv_degreeCountPGF_one`

## Source correspondence

Source file: `main.tex` (`arXiv:2201.07326v2`):

- `main.tex:56` (Cayley's `n ^ (n - 2)` formula): `ncard_labeledTreeSet`,
  `degreeRestrictedTreeCount_pos_eq_pow`.
- `main.tex:79-83` (Important Theorem): `degreePowerSeries`,
  `degreeRestrictedTreeCount_eq_factorial_mul_coeff`,
  `degreeRestrictedTreeCount_eq_factorial_mul_coeff_real`,
  `degreePolynomial_eq_sum_of_pos`.
- `main.tex:85-95` (Part I: polynomial-coefficient linear recurrence for finite `P`, and `1 ∈ P`
  requirement): `degreeRestrictedTreeCount_eq_zero_of_one_notMem`,
  `exists_polynomial_recurrence_degreeRestrictedTreeCount`,
  `exists_pRecursive_degreeRestrictedTreeCount`, `isDFinite_degreeRestrictedTreeCount`.
- `main.tex:108-135` (Part II: forbidden degree sets and `T1rn`/`T2rn`/`T3rn` sums):
  `degreeAvoidingTreeCount_eq_factorial_mul_coeff_exp_sub`,
  `degreeAvoidingTreeCount_eq_factorial_mul_coeff_exp_sub_real`,
  `degreeAvoidingTreeCount_eq_factorial_mul_coeff_exp_sub_sum`,
  `degreeAvoidingTreeCount_singleton_eq_factorial_mul_coeff`,
  `degreeAvoidingTreeCount_singleton_eq_sum_range`,
  `degreeAvoidingTreeCount_singleton_eq_sum`,
  `degreeAvoidingTreeCount_pair_eq_sum`,
  `degreeAvoidingTreeCount_triple_eq_sum`.
- `main.tex:200-217` (Weight-enumerator, univariate degree-count PGF, and moments):
  `treeWeight`, `weightedDegreeSeries`, `finsum_treeWeight_eq_factorial_smul_coeff`,
  `sum_treeWeight_eq_factorial_smul_coeff`, `finsum_mvPolynomial_treeWeight_eq`, `degreeCountPGF`,
  `degreeCountPGF_eq_factorial_div_pow_mul_coeff`, `deriv_degreeCountPGF_one`,
  `iterate_mul_deriv_degreeCountPGF_one`.
- Note on `main.tex:118-131`: in `main.tex:118`, the singleton forbidden-degree count for avoiding
  vertex degree `r ≥ 1` on `n ≥ 2` vertices is stated accurately as
  `(n - 2)! * [z ^ (n - 2)] (e ^ z - z ^ (r - 1) / (r - 1)!) ^ n`. In `main.tex:122`,
  `z ^ (r - 1)` is transcribed as `z ^ r`, which propagates `r * k` in place of `(r - 1) * k` into
  `main.tex:126` and the displayed closed-form sum on `main.tex:131` (`⌊(n - 2) / r⌋` and
  `n - 2 - r * k`). For `(r, n) = (2, 3)` and `(r, n) = (2, 4)`, the literal `main.tex:131` sum
  evaluates to `3` and `8`, whereas the actual counts of labeled trees avoiding degree `2` are `0`
  and `4` (`degreeAvoidingTreeCount_singleton_two_three_ne_unshifted_sum`,
  `degreeAvoidingTreeCount_singleton_two_four_ne_unshifted_sum`). The repaired closed-form sum
  with `(r - 1) * k` and upper limit `⌊(n - 2) / (r - 1)⌋` for `2 ≤ r` is proved in
  `degreeAvoidingTreeCount_singleton_eq_sum` (and for all `1 ≤ r` in
  `degreeAvoidingTreeCount_singleton_eq_sum_range`; see also `README.md`).
-/

@[expose] public section

open scoped Nat Polynomial PowerSeries

namespace Papers.arxiv_2201_07326

/-! ### 1. Canonical Labeled Tree Carriers and Cayley's Formula -/

/-- The set of all labeled trees on the canonical `n`-vertex carrier `Fin n`. -/
def labeledTreeSet (n : ℕ) : Set (SimpleGraph (Fin n)) :=
  {T | T.IsTree}

/-- Definitional unfolding of `labeledTreeSet`. -/
theorem labeledTreeSet_def (n : ℕ) :
    labeledTreeSet n = {T : SimpleGraph (Fin n) | T.IsTree} := by
  rfl

@[simp, grind =]
theorem mem_labeledTreeSet {n : ℕ} {T : SimpleGraph (Fin n)} :
    T ∈ labeledTreeSet n ↔ T.IsTree :=
  Iff.rfl

/-- Labeled trees on `Fin n` whose vertex degrees all belong to `P : Set ℕ`. -/
def degreeRestrictedTreeSet (P : Set ℕ) (n : ℕ) : Set (SimpleGraph (Fin n)) :=
  {T | T.IsTree ∧ ∀ v : Fin n, (T.neighborSet v).ncard ∈ P}

/-- Definitional unfolding of `degreeRestrictedTreeSet`. -/
theorem degreeRestrictedTreeSet_def (P : Set ℕ) (n : ℕ) :
    degreeRestrictedTreeSet P n =
      {T : SimpleGraph (Fin n) | T.IsTree ∧ ∀ v : Fin n, (T.neighborSet v).ncard ∈ P} := by
  rfl

@[simp, grind =]
theorem mem_degreeRestrictedTreeSet {P : Set ℕ} {n : ℕ} {T : SimpleGraph (Fin n)} :
    T ∈ degreeRestrictedTreeSet P n ↔ T.IsTree ∧ ∀ v : Fin n, (T.neighborSet v).ncard ∈ P :=
  Iff.rfl

/-- Number of labeled trees on `Fin n` whose vertex degrees all belong to `P`. -/
noncomputable def degreeRestrictedTreeCount (P : Set ℕ) (n : ℕ) : ℕ :=
  (degreeRestrictedTreeSet P n).ncard

/-- Definitional unfolding of `degreeRestrictedTreeCount`. -/
theorem degreeRestrictedTreeCount_def (P : Set ℕ) (n : ℕ) :
    degreeRestrictedTreeCount P n = (degreeRestrictedTreeSet P n).ncard := by
  rfl

/-- Labeled trees on `Fin n` in which no vertex has degree belonging to the forbidden set `F`. -/
def degreeAvoidingTreeSet (F : Set ℕ) (n : ℕ) : Set (SimpleGraph (Fin n)) :=
  {T | T.IsTree ∧ ∀ v : Fin n, (T.neighborSet v).ncard ∉ F}

/-- Definitional unfolding of `degreeAvoidingTreeSet`. -/
theorem degreeAvoidingTreeSet_def (F : Set ℕ) (n : ℕ) :
    degreeAvoidingTreeSet F n =
      {T : SimpleGraph (Fin n) | T.IsTree ∧ ∀ v : Fin n, (T.neighborSet v).ncard ∉ F} := by
  rfl

@[simp, grind =]
theorem mem_degreeAvoidingTreeSet {F : Set ℕ} {n : ℕ} {T : SimpleGraph (Fin n)} :
    T ∈ degreeAvoidingTreeSet F n ↔ T.IsTree ∧ ∀ v : Fin n, (T.neighborSet v).ncard ∉ F :=
  Iff.rfl

/-- Number of labeled trees on `Fin n` in which no vertex has degree in `F`. -/
noncomputable def degreeAvoidingTreeCount (F : Set ℕ) (n : ℕ) : ℕ :=
  (degreeAvoidingTreeSet F n).ncard

/-- Definitional unfolding of `degreeAvoidingTreeCount`. -/
theorem degreeAvoidingTreeCount_def (F : Set ℕ) (n : ℕ) :
    degreeAvoidingTreeCount F n = (degreeAvoidingTreeSet F n).ncard := by
  rfl

/-- For `2 ≤ n`, restricting `P` to positive integers leaves `degreeRestrictedTreeSet P n`
unchanged because every vertex of a tree on `n ≥ 2` vertices has positive degree. -/
theorem degreeRestrictedTreeSet_inter_pos {P : Set ℕ} {n : ℕ} (hn : 2 ≤ n) :
    degreeRestrictedTreeSet (P ∩ {d : ℕ | 1 ≤ d}) n = degreeRestrictedTreeSet P n := by
  have _ : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  ext T
  simp only [mem_degreeRestrictedTreeSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hT, h⟩ ↦ ⟨hT, fun v ↦ (h v).1⟩,
    fun ⟨hT, h⟩ ↦ ⟨hT, fun v ↦ ⟨h v, hT.pos_ncard_neighborSet v⟩⟩⟩

/-- For `2 ≤ n`, avoiding degrees in `F` is equivalent to restricting degrees to
`{d : ℕ | 1 ≤ d ∧ d ∉ F}`. -/
theorem degreeAvoidingTreeSet_eq_degreeRestrictedTreeSet (F : Set ℕ) {n : ℕ} (hn : 2 ≤ n) :
    degreeAvoidingTreeSet F n = degreeRestrictedTreeSet {d : ℕ | 1 ≤ d ∧ d ∉ F} n := by
  have _ : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  ext T
  simp only [mem_degreeAvoidingTreeSet, mem_degreeRestrictedTreeSet, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hT, h⟩ ↦ ⟨hT, fun v ↦ ⟨hT.pos_ncard_neighborSet v, h v⟩⟩,
    fun ⟨hT, h⟩ ↦ ⟨hT, fun v ↦ (h v).2⟩⟩

/-- For `2 ≤ n`, the count of `F`-avoiding labeled trees equals the count of labeled trees with
degrees restricted to `{d : ℕ | 1 ≤ d ∧ d ∉ F}`. -/
theorem degreeAvoidingTreeCount_eq_degreeRestrictedTreeCount (F : Set ℕ) {n : ℕ} (hn : 2 ≤ n) :
    degreeAvoidingTreeCount F n = degreeRestrictedTreeCount {d : ℕ | 1 ≤ d ∧ d ∉ F} n := by
  rw [degreeAvoidingTreeCount_def, degreeRestrictedTreeCount_def,
    degreeAvoidingTreeSet_eq_degreeRestrictedTreeSet F hn]

/-- **Cayley's labeled tree formula (`Fin n` set cardinality).** For `1 ≤ n`, there are
`n ^ (n - 2)` labeled trees on `Fin n`. -/
theorem ncard_labeledTreeSet {n : ℕ} (hn : 1 ≤ n) :
    (labeledTreeSet n).ncard = n ^ (n - 2) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  rw [labeledTreeSet_def, SimpleGraph.ncard_setOf_isTree, Nat.card_fin]

/-- Allowing all positive vertex degrees `{d : ℕ | 1 ≤ d}` on `Fin n` (`2 ≤ n`) recovers all
`n ^ (n - 2)` labeled trees. -/
theorem degreeRestrictedTreeCount_pos_eq_pow {n : ℕ} (hn : 2 ≤ n) :
    degreeRestrictedTreeCount {d : ℕ | 1 ≤ d} n = n ^ (n - 2) := by
  have _ : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have hset : degreeRestrictedTreeSet {d : ℕ | 1 ≤ d} n = labeledTreeSet n := by
    ext T
    simp only [mem_degreeRestrictedTreeSet, Set.mem_ofPred_eq, mem_labeledTreeSet]
    exact ⟨fun h ↦ h.1, fun hT ↦ ⟨hT, fun v ↦ hT.pos_ncard_neighborSet v⟩⟩
  rw [degreeRestrictedTreeCount_def, hset, ncard_labeledTreeSet (by omega)]

/-- Every tree on `n ≥ 2` vertices has leaves of degree `1`; consequently, if `1 ∉ P`, there are
`0` labeled trees on `Fin n` with vertex degrees in `P`. -/
theorem degreeRestrictedTreeCount_eq_zero_of_one_notMem {P : Set ℕ} {n : ℕ} (hn : 2 ≤ n)
    (h1 : 1 ∉ P) : degreeRestrictedTreeCount P n = 0 := by
  have _ : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have hempty : degreeRestrictedTreeSet P n = ∅ := by
    ext T
    simp only [mem_degreeRestrictedTreeSet, Set.mem_empty_iff_false, iff_false, not_and]
    intro hT hdeg
    have hge : ∀ v ∈ (Finset.univ : Finset (Fin n)), 1 ≤ (T.neighborSet v).ncard - 1 := by
      intro v _
      have hpos := hT.pos_ncard_neighborSet v
      have hne : (T.neighborSet v).ncard ≠ 1 := fun heq ↦ h1 (heq ▸ hdeg v)
      omega
    have hle := Finset.sum_le_sum hge
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      hT.sum_ncard_neighborSet_sub_one, Fintype.card_fin] at hle
    omega
  rw [degreeRestrictedTreeCount_def, hempty, Set.ncard_empty]

/-! ### 2. Weight-Enumerator Identity and Important Theorem -/

/-- Multiplicative vertex-degree weight `∏ v : Fin n, g ((T.neighborSet v).ncard)` of a graph `T`
on `Fin n`. -/
noncomputable def treeWeight {R : Type*} [CommSemiring R] {n : ℕ} (g : ℕ → R)
    (T : SimpleGraph (Fin n)) : R :=
  ∏ v : Fin n, g (T.neighborSet v).ncard

/-- Definitional unfolding of `treeWeight`. -/
theorem treeWeight_def {R : Type*} [CommSemiring R] {n : ℕ} (g : ℕ → R)
    (T : SimpleGraph (Fin n)) :
    treeWeight g T = ∏ v : Fin n, g (T.neighborSet v).ncard := by
  rfl

/-- Shifted exponential generating series `∑ k ≥ 0, (1 / k!) * g (k + 1) * X ^ k` encoding vertex
degree weights `g_1, g_2, …` over a commutative `ℚ`-algebra `A`. -/
noncomputable def weightedDegreeSeries (A : Type*) [CommRing A] [Algebra ℚ A]
    (g : ℕ → A) : PowerSeries A :=
  PowerSeries.mk fun k ↦ algebraMap ℚ A ((k.factorial : ℚ)⁻¹) * g (k + 1)

/-- Definitional unfolding of `weightedDegreeSeries`. -/
theorem weightedDegreeSeries_def (A : Type*) [CommRing A] [Algebra ℚ A] (g : ℕ → A) :
    weightedDegreeSeries A g =
      PowerSeries.mk fun k ↦ algebraMap ℚ A ((k.factorial : ℚ)⁻¹) * g (k + 1) := by
  rfl

@[simp, grind =]
theorem coeff_weightedDegreeSeries (A : Type*) [CommRing A] [Algebra ℚ A] (g : ℕ → A) (k : ℕ) :
    PowerSeries.coeff k (weightedDegreeSeries A g) =
      algebraMap ℚ A ((k.factorial : ℚ)⁻¹) * g (k + 1) :=
  PowerSeries.coeff_mk k _

private lemma weightedDegreeSeries_eq_egf (A : Type*) [CommRing A] [Algebra ℚ A] (g : ℕ → A) :
    weightedDegreeSeries A g = PowerSeries.egf (fun k ↦ g (k + 1)) := by
  ext k
  rw [coeff_weightedDegreeSeries, PowerSeries.coeff_egf, one_div]

private lemma finsum_isTree_fin_add_two {M : Type*} [AddCommMonoid M] (m : ℕ)
    (F : {T : SimpleGraph (Fin (m + 2)) // T.IsTree} → M) :
    (∑ᶠ T : {T : SimpleGraph (Fin (m + 2)) // T.IsTree}, F T) =
      ∑ f : Fin m → Fin (m + 2), F ((SimpleGraph.pruferEquiv m).symm f) := by
  classical
  let _ : Fintype {T : SimpleGraph (Fin (m + 2)) // T.IsTree} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv (SimpleGraph.pruferEquiv m) F
    (fun f ↦ F ((SimpleGraph.pruferEquiv m).symm f))
    (fun T ↦ congrArg F ((SimpleGraph.pruferEquiv m).symm_apply_apply T).symm)

/-- **Weight-enumerator generating-function formula (`finsum` form).** Over any commutative
`ℚ`-algebra `A`, for any degree-weight sequence `g : ℕ → A` and any `n ≥ 2`, summing
`treeWeight g T.1` over all labeled trees on `Fin n` yields
`(n - 2)! • [X ^ (n - 2)] (weightedDegreeSeries A g ^ n)`. -/
theorem finsum_treeWeight_eq_factorial_smul_coeff {A : Type*} [CommRing A] [Algebra ℚ A]
    (g : ℕ → A) {n : ℕ} (hn : 2 ≤ n) :
    (∑ᶠ T : {T : SimpleGraph (Fin n) // T.IsTree}, treeWeight g T.1) =
      (n - 2).factorial • PowerSeries.coeff (n - 2) (weightedDegreeSeries A g ^ n) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  classical
  rw [Nat.add_sub_cancel, weightedDegreeSeries_eq_egf,
    PowerSeries.factorial_smul_coeff_egf_pow (fun k ↦ g (k + 1)) (m + 2) m,
    finsum_isTree_fin_add_two]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [treeWeight_def, SimpleGraph.pruferEquiv_symm_apply]
  refine Finset.prod_congr rfl fun v _ ↦ congrArg g ?_
  rw [(SimpleGraph.ofPruferCode f).ncard_neighborSet v,
    SimpleGraph.degree_eq_card_pruferCode_add_one (SimpleGraph.ofPruferCode f)
      (SimpleGraph.isTree_ofPruferCode f) v,
    SimpleGraph.pruferCode_ofPruferCode f]

/-- **Weight-enumerator generating-function formula (`Fintype` sum form).** -/
theorem sum_treeWeight_eq_factorial_smul_coeff {A : Type*} [CommRing A] [Algebra ℚ A]
    (g : ℕ → A) {n : ℕ} (hn : 2 ≤ n) [Fintype {T : SimpleGraph (Fin n) // T.IsTree}] :
    (∑ T : {T : SimpleGraph (Fin n) // T.IsTree}, treeWeight g T.1) =
      (n - 2).factorial • PowerSeries.coeff (n - 2) (weightedDegreeSeries A g ^ n) := by
  rw [← finsum_eq_sum_of_fintype, finsum_treeWeight_eq_factorial_smul_coeff g hn]

/-- **Multivariate polynomial weight-enumerator over commuting indeterminates.** Specializing
`finsum_treeWeight_eq_factorial_smul_coeff` to `MvPolynomial ℕ ℚ` with `g_i = MvPolynomial.X i`
expresses the multivariate degree weight-enumerator of labeled trees on `Fin n` (`2 ≤ n`). -/
theorem finsum_mvPolynomial_treeWeight_eq {n : ℕ} (hn : 2 ≤ n) :
    (∑ᶠ T : {T : SimpleGraph (Fin n) // T.IsTree},
        treeWeight (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ) T.1) =
      (n - 2).factorial •
        PowerSeries.coeff (n - 2)
          (weightedDegreeSeries (MvPolynomial ℕ ℚ) MvPolynomial.X ^ n) :=
  finsum_treeWeight_eq_factorial_smul_coeff MvPolynomial.X hn

/-- Shifted exponential generating series `∑_{i ∈ P, i ≥ 1} X ^ (i - 1) / (i - 1)!` associated to
a set `P : Set ℕ` of allowed vertex degrees over a field `R`. -/
noncomputable def degreePowerSeries (R : Type*) [Field R] (P : Set ℕ) : PowerSeries R :=
  PowerSeries.mk fun k ↦ (Nat.succ ⁻¹' P).indicator (fun m ↦ ((m.factorial : R))⁻¹) k

/-- Definitional unfolding of `degreePowerSeries`. -/
theorem degreePowerSeries_def (R : Type*) [Field R] (P : Set ℕ) :
    degreePowerSeries R P =
      PowerSeries.mk fun k ↦ (Nat.succ ⁻¹' P).indicator (fun m ↦ ((m.factorial : R))⁻¹) k := by
  rfl

@[simp, grind =]
theorem coeff_degreePowerSeries (R : Type*) [Field R] (P : Set ℕ) (k : ℕ) :
    PowerSeries.coeff k (degreePowerSeries R P) =
      (Nat.succ ⁻¹' P).indicator (fun m ↦ ((m.factorial : R))⁻¹) k :=
  PowerSeries.coeff_mk k _

/-- When `k + 1 ∈ P`, the `k`-th coefficient of `degreePowerSeries R P` is `(k!)⁻¹`. -/
theorem coeff_degreePowerSeries_of_mem (R : Type*) [Field R] {P : Set ℕ} {k : ℕ}
    (hk : k + 1 ∈ P) :
    PowerSeries.coeff k (degreePowerSeries R P) = ((k.factorial : R))⁻¹ :=
  (coeff_degreePowerSeries R P k).trans (Set.indicator_of_mem (s := Nat.succ ⁻¹' P) hk _)

/-- When `k + 1 ∉ P`, the `k`-th coefficient of `degreePowerSeries R P` is `0`. -/
theorem coeff_degreePowerSeries_of_notMem (R : Type*) [Field R] {P : Set ℕ} {k : ℕ}
    (hk : k + 1 ∉ P) :
    PowerSeries.coeff k (degreePowerSeries R P) = 0 :=
  (coeff_degreePowerSeries R P k).trans (Set.indicator_of_notMem (s := Nat.succ ⁻¹' P) hk _)

private lemma weightedDegreeSeries_indicator_eq (R : Type*) [Field R] [CharZero R]
    (P : Set ℕ) :
    weightedDegreeSeries R (P.indicator fun _ ↦ (1 : R)) = degreePowerSeries R P := by
  ext k
  rw [coeff_weightedDegreeSeries, map_inv₀, map_natCast]
  by_cases hk : k + 1 ∈ P
  · rw [Set.indicator_of_mem hk, coeff_degreePowerSeries_of_mem R hk, mul_one]
  · rw [Set.indicator_of_notMem hk, coeff_degreePowerSeries_of_notMem R hk, mul_zero]

/-- **Important Theorem (arbitrary degree set, polymorphic characteristic-zero field form).**
For any (finite or infinite) set `P : Set ℕ`, any characteristic-zero field `R`, and any `n ≥ 2`,
the number of labeled trees on `Fin n` whose vertex degrees all belong to `P` satisfies
`(degreeRestrictedTreeCount P n : R) = (n - 2)! * [X ^ (n - 2)] (degreePowerSeries R P ^ n)`. -/
theorem degreeRestrictedTreeCount_eq_factorial_mul_coeff (R : Type*) [Field R] [CharZero R]
    (P : Set ℕ) {n : ℕ} (hn : 2 ≤ n) :
    (degreeRestrictedTreeCount P n : R) =
      ((n - 2).factorial : R) * PowerSeries.coeff (n - 2) (degreePowerSeries R P ^ n) := by
  classical
  let g : ℕ → R := P.indicator fun _ ↦ (1 : R)
  have hmain := finsum_treeWeight_eq_factorial_smul_coeff g hn
  rw [weightedDegreeSeries_indicator_eq R P, nsmul_eq_mul] at hmain
  rw [← hmain]
  let _ : Fintype {T : SimpleGraph (Fin n) // T.IsTree} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  have hterm : ∀ T : {T : SimpleGraph (Fin n) // T.IsTree},
      treeWeight g T.1 = if ∀ v : Fin n, (T.1.neighborSet v).ncard ∈ P then (1 : R) else 0 := by
    intro T
    rw [treeWeight_def]
    by_cases hall : ∀ v : Fin n, (T.1.neighborSet v).ncard ∈ P
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hall).elim]
      exact Finset.prod_eq_one fun v _ ↦ Set.indicator_of_mem (hall v) _
    · rw [ite_eq_right_iff.mpr fun h ↦ (hall h).elim]
      push Not at hall
      obtain ⟨v₀, hv₀⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ v₀) (Set.indicator_of_notMem hv₀ _)
  simp_rw [hterm]
  rw [Finset.sum_boole]
  congr 1
  rw [degreeRestrictedTreeCount_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun ⟨T, hT, hdeg⟩ ↦ ⟨⟨T, hT⟩, hdeg⟩
      invFun := fun ⟨⟨T, hT⟩, hdeg⟩ ↦ ⟨T, hT, hdeg⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }

/-- **Important Theorem (`ℝ` specialization).** For any (finite or infinite) set `P : Set ℕ` and
any `n ≥ 2`,
`(degreeRestrictedTreeCount P n : ℝ) = (n - 2)! * [X ^ (n - 2)] (degreePowerSeries ℝ P ^ n)`. -/
theorem degreeRestrictedTreeCount_eq_factorial_mul_coeff_real (P : Set ℕ) {n : ℕ} (hn : 2 ≤ n) :
    (degreeRestrictedTreeCount P n : ℝ) =
      ((n - 2).factorial : ℝ) * PowerSeries.coeff (n - 2) (degreePowerSeries ℝ P ^ n) :=
  degreeRestrictedTreeCount_eq_factorial_mul_coeff ℝ P hn

/-! ### 3. Part I: Finite Degree Sets and P-Recursive Linear Recurrences -/

/-- Polynomial in `ℚ[X]` whose coercion to `PowerSeries ℚ` equals `degreePowerSeries ℚ P` when
`P : Set ℕ` is finite. -/
noncomputable def degreePolynomial {P : Set ℕ} (hP : P.Finite) : ℚ[X] :=
  ∑ i ∈ hP.toFinset,
    if 1 ≤ i then Polynomial.monomial (i - 1) (((i - 1).factorial : ℚ)⁻¹) else 0

/-- Definitional unfolding of `degreePolynomial`. -/
theorem degreePolynomial_def {P : Set ℕ} (hP : P.Finite) :
    degreePolynomial hP =
      ∑ i ∈ hP.toFinset,
        if 1 ≤ i then Polynomial.monomial (i - 1) (((i - 1).factorial : ℚ)⁻¹) else 0 := by
  rfl

/-- When `P : Set ℕ` is a finite set of positive integers (`∀ i ∈ P, 1 ≤ i`), `degreePolynomial`
equals the unguarded monomial sum `∑ i ∈ hP.toFinset, X ^ (i - 1) / (i - 1)!`. -/
theorem degreePolynomial_eq_sum_of_pos {P : Set ℕ} (hP : P.Finite) (hpos : ∀ i ∈ P, 1 ≤ i) :
    degreePolynomial hP =
      ∑ i ∈ hP.toFinset, Polynomial.monomial (i - 1) (((i - 1).factorial : ℚ)⁻¹) := by
  rw [degreePolynomial_def]
  exact Finset.sum_congr rfl fun i hi ↦
    ite_eq_left_iff.mpr fun h ↦ (h (hpos i (hP.mem_toFinset.mp hi))).elim

/-- For any finite `P : Set ℕ`, the coercion of `degreePolynomial hP` to `PowerSeries ℚ` equals
`degreePowerSeries ℚ P`. -/
@[simp, grind =]
theorem coe_degreePolynomial {P : Set ℕ} (hP : P.Finite) :
    ((degreePolynomial hP : ℚ[X]) : PowerSeries ℚ) = degreePowerSeries ℚ P := by
  ext k
  rw [Polynomial.coeff_coe, degreePolynomial_def, Polynomial.finsetSum_coeff]
  by_cases hk : k + 1 ∈ P
  · rw [coeff_degreePowerSeries_of_mem ℚ hk,
      Finset.sum_eq_single (k + 1) _ (fun hnot ↦ (hnot (hP.mem_toFinset.mpr hk)).elim)]
    · simp
    · intro i _ hne
      split_ifs with hi
      · rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        split_ifs
        · omega
        · rfl
      · simp
  · rw [coeff_degreePowerSeries_of_notMem ℚ hk]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiP : i ∈ P := hP.mem_toFinset.mp hi
    split_ifs with h1
    · rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      split_ifs
      · have hik : i = k + 1 := by omega
        rw [hik] at hiP
        exact False.elim (hk hiP)
      · rfl
    · simp

private lemma subst_coe_polynomial {R : Type*} [CommRing R] (p : R[X]) {f : R⟦X⟧}
    (hf : PowerSeries.HasSubst f) :
    (p : R⟦X⟧).subst f = Polynomial.eval₂ PowerSeries.C f p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.coe_add, ← PowerSeries.coe_substAlgHom hf, map_add,
      PowerSeries.coe_substAlgHom, ihp, ihq, Polynomial.eval₂_add]
  | monomial m c =>
    have hmon : Polynomial.monomial m c = Polynomial.C c * Polynomial.X ^ m := by
      ext k
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      by_cases hk : m = k
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    rw [hmon, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
      Polynomial.coe_X, ← PowerSeries.coe_substAlgHom hf, map_mul, map_pow,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_C, PowerSeries.subst_X hf,
      ← hmon, Polynomial.eval₂_monomial]
    rfl

private lemma isAlgebraic_implicitTreeSeries_of_polynomial (p : ℚ[X]) :
    IsAlgebraic ℚ[X] (PowerSeries.implicitTreeSeries (p : ℚ⟦X⟧)) := by
  let T : ℚ⟦X⟧ := PowerSeries.implicitTreeSeries (p : ℚ⟦X⟧)
  let Q : (ℚ[X])[X] :=
    Polynomial.X - Polynomial.C (Polynomial.X : ℚ[X]) * p.map Polynomial.C
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have h1 := congrArg (fun r : ℚ[X] ↦ r.coeff 0) (congrArg (fun F : (ℚ[X])[X] ↦ F.coeff 1) h0)
    simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_map, Polynomial.coeff_zero, AddMonoidAlgebra.coeff_one_zero] at h1
    rw [Polynomial.coeff_X_mul_zero, sub_zero] at h1
    exact one_ne_zero h1
  refine ⟨Q, hQ_ne, ?_⟩
  have hmap : Polynomial.aeval T (p.map (Polynomial.C : ℚ →+* ℚ[X])) =
      Polynomial.eval₂ PowerSeries.C T p := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap ℚ[X] ℚ⟦X⟧).comp Polynomial.C = PowerSeries.C := by
      ext q
      simp [PowerSeries.algebraMap_apply']
    rw [hcomp]
  have hX : Polynomial.aeval T (Polynomial.C (Polynomial.X : ℚ[X])) = PowerSeries.X := by
    simp [PowerSeries.algebraMap_apply']
  rw [map_sub, Polynomial.aeval_X, map_mul, hX, hmap,
    ← subst_coe_polynomial p (PowerSeries.hasSubst_implicitTreeSeries (p : ℚ⟦X⟧)),
    ← PowerSeries.implicitTreeSeries_eq_X_mul_subst (p : ℚ⟦X⟧)]
  exact sub_self T

private lemma factorial_add_eq_mul_prod (M d : ℕ) :
    ((M + d).factorial : ℚ) =
      (M.factorial : ℚ) * ∏ l ∈ Finset.range d, ((M + l + 1 : ℕ) : ℚ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Nat.factorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ]
    ring

/-- **Part I: Unpadded polynomial-coefficient linear recurrence (`n ≥ 2`).** Whenever `P : Set ℕ`
is finite, there exist an order `r : ℕ` and polynomials `q : Fin (r + 1) → ℚ[X]` with nonzero
leading polynomial `q (Fin.last r) ≠ 0` (and no artificial factor vanishing at `0` or `1`) such
that `∑ j : Fin (r + 1), (q j).eval (n : ℚ) * (degreeRestrictedTreeCount P (n + j) : ℚ) = 0` for
every `n ≥ 2`. -/
theorem exists_polynomial_recurrence_degreeRestrictedTreeCount {P : Set ℕ} (hP : P.Finite) :
    ∃ (r : ℕ) (q : Fin (r + 1) → ℚ[X]), q (Fin.last r) ≠ 0 ∧
      ∀ n : ℕ, 2 ≤ n →
        ∑ j : Fin (r + 1),
          (q j).eval (n : ℚ) * (degreeRestrictedTreeCount P (n + j) : ℚ) = 0 := by
  let T : ℚ⟦X⟧ := PowerSeries.implicitTreeSeries (degreePowerSeries ℚ P)
  have halg_T : IsAlgebraic ℚ[X] T := by
    rw [show T = PowerSeries.implicitTreeSeries ((degreePolynomial hP : ℚ[X]) : ℚ⟦X⟧) by
      rw [coe_degreePolynomial]]
    exact isAlgebraic_implicitTreeSeries_of_polynomial (degreePolynomial hP)
  have halg_sq : IsAlgebraic ℚ[X] (T ^ 2) := by
    rw [sq]
    exact PowerSeries.isAlgebraic_mul_of_isAlgebraic halg_T halg_T
  have hdf : PowerSeries.IsDFinite ℚ (T ^ 2) :=
    PowerSeries.isDFinite_of_isAlgebraic halg_sq
  obtain ⟨r, q0, hq0_last, hrec0⟩ := PowerSeries.isDFinite_iff_pRecursive.mp hdf
  let Q : Fin (r + 1) → ℚ[X] := fun j ↦
    q0 j *
      (∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (k : ℚ))) *
      (∏ l ∈ Finset.range (r - j), (Polynomial.X + Polynomial.C ((j : ℚ) + (l : ℚ) - 1)))
  have hQ_last : Q (Fin.last r) ≠ 0 := by
    dsimp only [Q]
    rw [Fin.val_last, Nat.sub_self, Finset.prod_range_zero, mul_one]
    refine mul_ne_zero hq0_last (Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_)
    intro hk0
    have hdeg := congrArg Polynomial.natDegree hk0
    rw [Polynomial.natDegree_X_add_C] at hdeg
    exact one_ne_zero hdeg
  refine ⟨r, Q, hQ_last, fun n hn ↦ ?_⟩
  have hrel : ∀ N : ℕ, 2 ≤ N →
      ((N : ℚ) * ((N - 2).factorial : ℚ)) * PowerSeries.coeff N (T ^ 2) =
        2 * (degreeRestrictedTreeCount P N : ℚ) := by
    intro N hN
    have hlb := PowerSeries.nsmul_coeff_succ_implicitTreeSeries_pow
      (degreePowerSeries ℚ P) (k := 2) (n := N - 1) (by omega) (by omega)
    rw [show N - 1 + 1 = N by omega, show N - (2 : ℕ) = N - 2 from rfl, nsmul_eq_mul,
      nsmul_eq_mul] at hlb
    have himp := degreeRestrictedTreeCount_eq_factorial_mul_coeff ℚ P hN
    rw [himp]
    calc
      ((N : ℚ) * ((N - 2).factorial : ℚ)) * PowerSeries.coeff N (T ^ 2)
        = ((N - 2).factorial : ℚ) * ((N : ℚ) * PowerSeries.coeff N (T ^ 2)) := by ring
      _ = ((N - 2).factorial : ℚ) *
            (((2 : ℕ) : ℚ) * PowerSeries.coeff (N - 2) (degreePowerSeries ℚ P ^ N)) := by
            rw [hlb]
      _ = 2 * (((N - 2).factorial : ℚ) * PowerSeries.coeff (N - 2) (degreePowerSeries ℚ P ^ N)) :=
            by push_cast; ring
  have h2sum : (2 : ℚ) * ∑ j : Fin (r + 1),
      (Q j).eval (n : ℚ) * (degreeRestrictedTreeCount P (n + j) : ℚ) =
        ((∏ k : Fin (r + 1), ((n : ℚ) + (k : ℚ))) * ((n + r - 2).factorial : ℚ)) *
          ∑ j : Fin (r + 1), (q0 j).eval (n : ℚ) * PowerSeries.coeff (n + j) (T ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_le : (j : ℕ) ≤ r := Nat.lt_succ_iff.mp j.isLt
    have hprod_k : ∏ k : Fin (r + 1), ((n : ℚ) + (k : ℚ)) =
        ((n + j : ℕ) : ℚ) * ∏ k ∈ Finset.univ.erase j, ((n : ℚ) + (k : ℚ)) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k : Fin (r + 1) ↦ (n : ℚ) + (k : ℚ))
        (Finset.mem_univ j), Nat.cast_add]
    have hprod_fac : ((n + r - 2).factorial : ℚ) =
        ((n + j - 2).factorial : ℚ) *
          ∏ l ∈ Finset.range (r - j), ((n : ℚ) + (j : ℚ) + (l : ℚ) - 1) := by
      have hadd : n + r - 2 = (n + j - 2) + (r - j) := by omega
      rw [hadd, factorial_add_eq_mul_prod]
      congr 1
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      have hnat : n + (j : ℕ) - 2 + l + 1 + 1 = n + (j : ℕ) + l := by omega
      have hcast : ((n + (j : ℕ) - 2 + l + 1 : ℕ) : ℚ) + 1 = (n : ℚ) + (j : ℚ) + (l : ℚ) := by
        exact_mod_cast hnat
      linarith
    have heval_Q : (Q j).eval (n : ℚ) =
        (q0 j).eval (n : ℚ) *
          (∏ k ∈ Finset.univ.erase j, ((n : ℚ) + (k : ℚ))) *
          (∏ l ∈ Finset.range (r - j), ((n : ℚ) + (j : ℚ) + (l : ℚ) - 1)) := by
      dsimp only [Q]
      rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod]
      congr 1
      · congr 1
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        simp
      · refine Finset.prod_congr rfl fun l _ ↦ ?_
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        ring
    have hrel_j := hrel (n + j) (by omega)
    calc
      (2 : ℚ) * ((Q j).eval (n : ℚ) * (degreeRestrictedTreeCount P (n + j) : ℚ))
        = (Q j).eval (n : ℚ) * (2 * (degreeRestrictedTreeCount P (n + j) : ℚ)) := by ring
      _ = (Q j).eval (n : ℚ) *
            ((((n + j : ℕ) : ℚ) * ((n + j - 2).factorial : ℚ)) *
              PowerSeries.coeff (n + j) (T ^ 2)) := by rw [← hrel_j]
      _ = ((∏ k : Fin (r + 1), ((n : ℚ) + (k : ℚ))) * ((n + r - 2).factorial : ℚ)) *
            ((q0 j).eval (n : ℚ) * PowerSeries.coeff (n + j) (T ^ 2)) := by
          rw [heval_Q, hprod_k, hprod_fac]
          ring
  have hzero : ∑ j : Fin (r + 1), (q0 j).eval (n : ℚ) * PowerSeries.coeff (n + j) (T ^ 2) = 0 := by
    simpa only [smul_eq_mul] using hrec0 n
  rw [hzero, mul_zero] at h2sum
  exact (mul_eq_zero.mp h2sum).resolve_left two_ne_zero

/-- **Part I: Global P-recursive linear recurrence (`∀ n : ℕ`).** For every finite `P : Set ℕ`,
the sequence `n ↦ (degreeRestrictedTreeCount P n : ℚ)` satisfies a nontrivial polynomial-coefficient
linear recurrence on all of `ℕ`. -/
theorem exists_pRecursive_degreeRestrictedTreeCount {P : Set ℕ} (hP : P.Finite) :
    ∃ (r : ℕ) (q : Fin (r + 1) → ℚ[X]), q (Fin.last r) ≠ 0 ∧
      ∀ n : ℕ,
        ∑ j : Fin (r + 1),
          (q j).eval (n : ℚ) * (degreeRestrictedTreeCount P (n + j) : ℚ) = 0 := by
  obtain ⟨r, q0, hq0, hrec⟩ := exists_polynomial_recurrence_degreeRestrictedTreeCount hP
  let pad : ℚ[X] := Polynomial.X * (Polynomial.X - 1)
  have hpad_ne : pad ≠ 0 := mul_ne_zero Polynomial.X_ne_zero fun h ↦ by
    have hev := congrArg (Polynomial.eval 0) h
    norm_num at hev
  refine ⟨r, fun j ↦ pad * q0 j, mul_ne_zero hpad_ne hq0, fun n ↦ ?_⟩
  rcases n with _ | _ | m
  · simp [pad]
  · simp [pad]
  · have hm : 2 ≤ m + 2 := by omega
    have hfactor : ∀ j : Fin (r + 1),
        (pad * q0 j).eval ((m + 2 : ℕ) : ℚ) * (degreeRestrictedTreeCount P (m + 2 + j) : ℚ) =
          pad.eval ((m + 2 : ℕ) : ℚ) *
            ((q0 j).eval ((m + 2 : ℕ) : ℚ) * (degreeRestrictedTreeCount P (m + 2 + j) : ℚ)) :=
      fun j ↦ by rw [Polynomial.eval_mul, mul_assoc]
    simp_rw [hfactor, ← Finset.mul_sum, hrec (m + 2) hm, mul_zero]

/-- **Part I: D-finiteness of the ordinary generating series of `degreeRestrictedTreeCount P`.**
For any finite `P : Set ℕ`, `∑ n ≥ 0, a_P(n) X ^ n` is D-finite over `ℚ`. -/
theorem isDFinite_degreeRestrictedTreeCount {P : Set ℕ} (hP : P.Finite) :
    PowerSeries.IsDFinite ℚ
      (PowerSeries.mk fun n ↦ (degreeRestrictedTreeCount P n : ℚ)) := by
  obtain ⟨r, q, hq, hrec⟩ := exists_pRecursive_degreeRestrictedTreeCount hP
  exact PowerSeries.isDFinite_iff_pRecursive.mpr ⟨r, q, hq, fun n ↦ by
    simpa only [PowerSeries.coeff_mk, smul_eq_mul] using hrec n⟩

/-! ### 4. Part II: Forbidden Degree Sets, Closed-Form Sums, and Counterexamples -/

/-- Over any characteristic-zero field `R`, `degreePowerSeries R {i : ℕ | 1 ≤ i}` equals the formal
exponential series `PowerSeries.exp R`. -/
@[simp, grind =]
theorem degreePowerSeries_pos_eq_exp (R : Type*) [Field R] [CharZero R] :
    degreePowerSeries R {i : ℕ | 1 ≤ i} = PowerSeries.exp R := by
  ext k
  rw [coeff_degreePowerSeries_of_mem R (P := {i : ℕ | 1 ≤ i}) (Nat.le_add_left 1 k),
    PowerSeries.coeff_exp, one_div, map_inv₀, map_natCast]

/-- Over any characteristic-zero field `R` and for any forbidden set `F : Set ℕ`, the allowed-degree
series `degreePowerSeries R {d : ℕ | 1 ≤ d ∧ d ∉ F}` equals `PowerSeries.exp R -
degreePowerSeries R F`. -/
theorem degreePowerSeries_avoiding_eq_exp_sub (R : Type*) [Field R] [CharZero R] (F : Set ℕ) :
    degreePowerSeries R {d : ℕ | 1 ≤ d ∧ d ∉ F} =
      PowerSeries.exp R - degreePowerSeries R F := by
  ext k
  rw [map_sub, PowerSeries.coeff_exp, one_div, map_inv₀, map_natCast]
  by_cases hk : k + 1 ∈ F
  · rw [coeff_degreePowerSeries_of_notMem R (P := {d : ℕ | 1 ≤ d ∧ d ∉ F}) (fun h ↦ h.2 hk),
      coeff_degreePowerSeries_of_mem R hk, sub_self]
  · rw [coeff_degreePowerSeries_of_mem R (P := {d : ℕ | 1 ≤ d ∧ d ∉ F}) ⟨Nat.le_add_left 1 k, hk⟩,
      coeff_degreePowerSeries_of_notMem R hk, sub_zero]

/-- **Forbidden-set generating-function formula (polymorphic characteristic-zero field form).**
For any forbidden set `F : Set ℕ`, any characteristic-zero field `R`, and any `n ≥ 2`,
`(degreeAvoidingTreeCount F n : R) =
(n - 2)! * [X ^ (n - 2)] ((exp R - degreePowerSeries R F) ^ n)`. -/
theorem degreeAvoidingTreeCount_eq_factorial_mul_coeff_exp_sub (R : Type*) [Field R] [CharZero R]
    (F : Set ℕ) {n : ℕ} (hn : 2 ≤ n) :
    (degreeAvoidingTreeCount F n : R) =
      ((n - 2).factorial : R) *
        PowerSeries.coeff (n - 2) ((PowerSeries.exp R - degreePowerSeries R F) ^ n) := by
  rw [degreeAvoidingTreeCount_eq_degreeRestrictedTreeCount F hn,
    degreeRestrictedTreeCount_eq_factorial_mul_coeff R _ hn,
    degreePowerSeries_avoiding_eq_exp_sub]

/-- **Forbidden-set generating-function formula (`ℝ` form).** -/
theorem degreeAvoidingTreeCount_eq_factorial_mul_coeff_exp_sub_real (F : Set ℕ) {n : ℕ}
    (hn : 2 ≤ n) :
    (degreeAvoidingTreeCount F n : ℝ) =
      ((n - 2).factorial : ℝ) *
        PowerSeries.coeff (n - 2) ((PowerSeries.exp ℝ - degreePowerSeries ℝ F) ^ n) :=
  degreeAvoidingTreeCount_eq_factorial_mul_coeff_exp_sub ℝ F hn

/-- **Finite forbidden-set generating-function formula (`∑_{i ∈ F} X ^ (i - 1) / (i - 1)!` form).**
When `F : Set ℕ` is a finite set of positive integers (`∀ i ∈ F, 1 ≤ i`) and `2 ≤ n`,
`degreePowerSeries ℝ F` expands as the finite monomial sum over `hF_fin.toFinset`. -/
theorem degreeAvoidingTreeCount_eq_factorial_mul_coeff_exp_sub_sum {F : Set ℕ}
    (hF_fin : F.Finite) (hF : ∀ i ∈ F, 1 ≤ i) {n : ℕ} (hn : 2 ≤ n) :
    (degreeAvoidingTreeCount F n : ℝ) =
      ((n - 2).factorial : ℝ) *
        PowerSeries.coeff (n - 2)
          ((PowerSeries.exp ℝ -
            ∑ i ∈ hF_fin.toFinset,
              PowerSeries.C (((i - 1).factorial : ℝ)⁻¹) * PowerSeries.X ^ (i - 1)) ^ n) := by
  rw [degreeAvoidingTreeCount_eq_factorial_mul_coeff_exp_sub ℝ F hn]
  have hser : degreePowerSeries ℝ F =
      ∑ i ∈ hF_fin.toFinset,
        PowerSeries.C (((i - 1).factorial : ℝ)⁻¹) * PowerSeries.X ^ (i - 1) := by
    ext k
    rw [map_sum]
    by_cases hk : k + 1 ∈ F
    · rw [coeff_degreePowerSeries_of_mem ℝ hk,
        Finset.sum_eq_single (k + 1) _ (fun hnot ↦ (hnot (hF_fin.mem_toFinset.mpr hk)).elim)]
      · simp
      · intro i hi hne
        have h1 : 1 ≤ i := hF i (hF_fin.mem_toFinset.mp hi)
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
          ite_eq_right_iff.mpr fun h ↦ (hne (by omega)).elim, mul_zero]
    · rw [coeff_degreePowerSeries_of_notMem ℝ hk]
      symm
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hiF : i ∈ F := hF_fin.mem_toFinset.mp hi
      have h1 : 1 ≤ i := hF i hiF
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
        ite_eq_right_iff.mpr fun h ↦ (hk (by rw [h, Nat.sub_add_cancel h1]; exact hiF)).elim,
        mul_zero]
  rw [hser]

/-- Additivity of `degreePowerSeries` over disjoint degree sets. -/
theorem degreePowerSeries_union_disjoint (R : Type*) [Field R] {S T : Set ℕ}
    (hST : Disjoint S T) :
    degreePowerSeries R (S ∪ T) = degreePowerSeries R S + degreePowerSeries R T := by
  ext k
  rw [map_add]
  by_cases hkS : k + 1 ∈ S
  · have hkT : k + 1 ∉ T := Set.disjoint_left.mp hST hkS
    rw [coeff_degreePowerSeries_of_mem R (Or.inl hkS), coeff_degreePowerSeries_of_mem R hkS,
      coeff_degreePowerSeries_of_notMem R hkT, add_zero]
  · by_cases hkT : k + 1 ∈ T
    · rw [coeff_degreePowerSeries_of_mem R (Or.inr hkT), coeff_degreePowerSeries_of_notMem R hkS,
        coeff_degreePowerSeries_of_mem R hkT, zero_add]
    · have hkU : k + 1 ∉ S ∪ T := fun h ↦ h.elim hkS hkT
      rw [coeff_degreePowerSeries_of_notMem R hkU, coeff_degreePowerSeries_of_notMem R hkS,
        coeff_degreePowerSeries_of_notMem R hkT, add_zero]

/-- For `1 ≤ r`, `degreePowerSeries R {r}` is the monomial `((r - 1)!)⁻¹ * X ^ (r - 1)`. -/
theorem degreePowerSeries_singleton (R : Type*) [Field R] {r : ℕ} (hr : 1 ≤ r) :
    degreePowerSeries R {r} =
      PowerSeries.C (((r - 1).factorial : R)⁻¹) * PowerSeries.X ^ (r - 1) := by
  ext k
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases hk : k = r - 1
  · subst hk
    rw [coeff_degreePowerSeries_of_mem R (by simp [Nat.sub_add_cancel hr]),
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_one]
  · have hne : k + 1 ≠ r := by omega
    rw [coeff_degreePowerSeries_of_notMem R (by simp [hne]),
      ite_eq_right_iff.mpr fun h ↦ (hk h).elim, mul_zero]

/-- **Singleton forbidden-degree generating-function formula.** For `1 ≤ r` and `2 ≤ n`, the number
of labeled trees on `Fin n` in which no vertex has degree `r` equals
`(n - 2)! * [X ^ (n - 2)] ((exp ℝ - ((r - 1)!)⁻¹ * X ^ (r - 1)) ^ n)`. -/
theorem degreeAvoidingTreeCount_singleton_eq_factorial_mul_coeff {r n : ℕ} (hr : 1 ≤ r)
    (hn : 2 ≤ n) :
    (degreeAvoidingTreeCount {r} n : ℝ) =
      ((n - 2).factorial : ℝ) *
        PowerSeries.coeff (n - 2)
          ((PowerSeries.exp ℝ -
            PowerSeries.C (((r - 1).factorial : ℝ)⁻¹) * PowerSeries.X ^ (r - 1)) ^ n) := by
  rw [degreeAvoidingTreeCount_eq_factorial_mul_coeff_exp_sub ℝ {r} hn,
    degreePowerSeries_singleton ℝ hr]

private lemma coeff_sub_C_mul_X_pow_pow {R : Type*} [CommRing R] (f : R⟦X⟧) (c : R) (d M N : ℕ) :
    PowerSeries.coeff N ((f - PowerSeries.C c * PowerSeries.X ^ d) ^ M) =
      ∑ k ∈ Finset.range (M + 1),
        if d * k ≤ N then
          (-1 : R) ^ k * (M.choose k : R) * c ^ k *
            PowerSeries.coeff (N - d * k) (f ^ (M - k))
        else 0 := by
  rw [sub_eq_neg_add, add_pow, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : (-(PowerSeries.C c * PowerSeries.X ^ d)) ^ k * f ^ (M - k) * (M.choose k : R⟦X⟧) =
      PowerSeries.C ((-1 : R) ^ k * (M.choose k : R) * c ^ k) *
        (PowerSeries.X ^ (d * k) * f ^ (M - k)) := by
    rw [neg_eq_neg_one_mul, mul_pow, mul_pow, ← map_pow, ← pow_mul,
      show (-1 : R⟦X⟧) = PowerSeries.C (-1) by simp, ← map_pow,
      show (M.choose k : R⟦X⟧) = PowerSeries.C (M.choose k : R) by simp,
      map_mul, map_mul]
    ring
  rw [hterm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> ring

private lemma coeff_exp_pow (L m : ℕ) :
    PowerSeries.coeff m (PowerSeries.exp ℝ ^ L) = (L : ℝ) ^ m / (m.factorial : ℝ) := by
  have hegf := PowerSeries.factorial_smul_coeff_egf_pow (fun _ : ℕ ↦ (1 : ℝ)) L m
  simp only [PowerSeries.egf_const_one, nsmul_eq_mul, Finset.prod_const_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, mul_one, Nat.cast_pow] at hegf
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [eq_div_iff hfac_ne, mul_comm]
  exact hegf

/-- **Singleton forbidden-degree closed-form sum (uniform all-`r ≥ 1` form).** Valid for every
`1 ≤ r` (including `r = 1`) and every `2 ≤ n`. -/
theorem degreeAvoidingTreeCount_singleton_eq_sum_range {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) :
    (degreeAvoidingTreeCount {r} n : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        if (r - 1) * k ≤ n - 2 then
          (-1 : ℝ) ^ k * (n.choose k : ℝ) * (1 / ((r - 1).factorial : ℝ) ^ k) *
            (((n - 2).factorial : ℝ) * ((n - k : ℕ) : ℝ) ^ (n - 2 - (r - 1) * k) /
              ((n - 2 - (r - 1) * k).factorial : ℝ))
        else 0 := by
  rw [degreeAvoidingTreeCount_singleton_eq_factorial_mul_coeff hr hn,
    coeff_sub_C_mul_X_pow_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · rw [coeff_exp_pow, inv_pow, one_div]
    ring
  · simp

/-- **Singleton forbidden-degree closed-form sum (`2 ≤ r`, repaired `T1rn` formula).** For `2 ≤ r`
and `2 ≤ n`, the number of labeled trees on `Fin n` avoiding vertex degree `r` equals the single
alternating sum over `0 ≤ k ≤ ⌊(n - 2) / (r - 1)⌋` with `(r - 1) * k` in the exponent and
denominator factorial. -/
theorem degreeAvoidingTreeCount_singleton_eq_sum {r n : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ n) :
    (degreeAvoidingTreeCount {r} n : ℝ) =
      ∑ k ∈ Finset.range ((n - 2) / (r - 1) + 1),
        (-1 : ℝ) ^ k * (n.choose k : ℝ) * (1 / ((r - 1).factorial : ℝ) ^ k) *
          (((n - 2).factorial : ℝ) * ((n - k : ℕ) : ℝ) ^ (n - 2 - (r - 1) * k) /
            ((n - 2 - (r - 1) * k).factorial : ℝ)) := by
  rw [degreeAvoidingTreeCount_singleton_eq_sum_range (by omega) hn]
  have hpos : 0 < r - 1 := by omega
  have hbound : (n - 2) / (r - 1) + 1 ≤ n + 1 := by
    have hdiv : (n - 2) / (r - 1) ≤ n - 2 := Nat.div_le_self _ _
    omega
  rw [← Finset.sum_subset (Finset.range_mono hbound)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    have hle : (r - 1) * k ≤ n - 2 := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hpos).mp hk
    rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim]
  · intro k _ hk_not
    rw [Finset.mem_range, not_lt] at hk_not
    have hgt : n - 2 < (r - 1) * k := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hpos).mp (by omega)
    rw [ite_eq_right_iff.mpr (by omega)]

/-- **Double-sum closed-form formula for two distinct forbidden degrees (`T2rn`).** For distinct
`r₁ ≠ r₂` with `1 ≤ r₁`, `1 ≤ r₂`, and `2 ≤ n`, `degreeAvoidingTreeCount {r₁, r₂} n` is given by
the alternating double sum over `k₁` and `k₂` with `(r₁ - 1) * k₁ + (r₂ - 1) * k₂ ≤ n - 2`. -/
theorem degreeAvoidingTreeCount_pair_eq_sum {r₁ r₂ n : ℕ} (hne : r₁ ≠ r₂) (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) (hn : 2 ≤ n) :
    (degreeAvoidingTreeCount {r₁, r₂} n : ℝ) =
      ∑ k₁ ∈ Finset.range (n + 1), ∑ k₂ ∈ Finset.range (n - k₁ + 1),
        if (r₁ - 1) * k₁ + (r₂ - 1) * k₂ ≤ n - 2 then
          (-1 : ℝ) ^ (k₁ + k₂) * (n.choose k₁ : ℝ) * ((n - k₁).choose k₂ : ℝ) *
            (1 / (((r₁ - 1).factorial : ℝ) ^ k₁ * ((r₂ - 1).factorial : ℝ) ^ k₂)) *
            (((n - 2).factorial : ℝ) *
              ((n - k₁ - k₂ : ℕ) : ℝ) ^ (n - 2 - ((r₁ - 1) * k₁ + (r₂ - 1) * k₂)) /
              ((n - 2 - ((r₁ - 1) * k₁ + (r₂ - 1) * k₂)).factorial : ℝ))
        else 0 := by
  have hpair : ({r₁, r₂} : Set ℕ) = {r₂} ∪ {r₁} := by
    ext x
    simp
  have hdisj : Disjoint ({r₂} : Set ℕ) {r₁} :=
    Set.disjoint_singleton.mpr hne.symm
  rw [degreeAvoidingTreeCount_eq_factorial_mul_coeff_exp_sub ℝ {r₁, r₂} hn, hpair,
    degreePowerSeries_union_disjoint ℝ hdisj, degreePowerSeries_singleton ℝ hr₂,
    degreePowerSeries_singleton ℝ hr₁, ← sub_sub, coeff_sub_C_mul_X_pow_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  by_cases hk₁ : (r₁ - 1) * k₁ ≤ n - 2
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hk₁).elim, coeff_sub_C_mul_X_pow_pow, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    by_cases hk₂ : (r₂ - 1) * k₂ ≤ n - 2 - (r₁ - 1) * k₁
    · have hsum_le : (r₁ - 1) * k₁ + (r₂ - 1) * k₂ ≤ n - 2 := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ (h hk₂).elim, ite_eq_left_iff.mpr fun h ↦ (h hsum_le).elim,
        coeff_exp_pow, show n - 2 - (r₁ - 1) * k₁ - (r₂ - 1) * k₂ =
          n - 2 - ((r₁ - 1) * k₁ + (r₂ - 1) * k₂) by omega,
        pow_add, one_div, mul_inv, inv_pow, inv_pow]
      ring
    · have hnot : ¬ ((r₁ - 1) * k₁ + (r₂ - 1) * k₂ ≤ n - 2) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hk₂ h).elim, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
      simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hk₁ h).elim, mul_zero]
    symm
    refine Finset.sum_eq_zero fun k₂ _ ↦ ?_
    have hnot : ¬ ((r₁ - 1) * k₁ + (r₂ - 1) * k₂ ≤ n - 2) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]

/-- **Triple-sum closed-form formula for three pairwise distinct forbidden degrees (`T3rn`).** -/
theorem degreeAvoidingTreeCount_triple_eq_sum {r₁ r₂ r₃ n : ℕ} (h₁₂ : r₁ ≠ r₂) (h₁₃ : r₁ ≠ r₃)
    (h₂₃ : r₂ ≠ r₃) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hr₃ : 1 ≤ r₃) (hn : 2 ≤ n) :
    (degreeAvoidingTreeCount {r₁, r₂, r₃} n : ℝ) =
      ∑ k₁ ∈ Finset.range (n + 1), ∑ k₂ ∈ Finset.range (n - k₁ + 1),
        ∑ k₃ ∈ Finset.range (n - k₁ - k₂ + 1),
          if (r₁ - 1) * k₁ + (r₂ - 1) * k₂ + (r₃ - 1) * k₃ ≤ n - 2 then
            (-1 : ℝ) ^ (k₁ + k₂ + k₃) * (n.choose k₁ : ℝ) * ((n - k₁).choose k₂ : ℝ) *
              ((n - k₁ - k₂).choose k₃ : ℝ) *
              (1 / (((r₁ - 1).factorial : ℝ) ^ k₁ * ((r₂ - 1).factorial : ℝ) ^ k₂ *
                ((r₃ - 1).factorial : ℝ) ^ k₃)) *
              (((n - 2).factorial : ℝ) *
                ((n - k₁ - k₂ - k₃ : ℕ) : ℝ) ^
                  (n - 2 - ((r₁ - 1) * k₁ + (r₂ - 1) * k₂ + (r₃ - 1) * k₃)) /
                ((n - 2 - ((r₁ - 1) * k₁ + (r₂ - 1) * k₂ + (r₃ - 1) * k₃)).factorial : ℝ))
          else 0 := by
  have htriple : ({r₁, r₂, r₃} : Set ℕ) = ({r₃} ∪ {r₂}) ∪ {r₁} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    tauto
  have hdisj₁ : Disjoint (({r₃} : Set ℕ) ∪ {r₂}) {r₁} := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨rfl | rfl, rfl⟩
    · exact h₁₃ rfl
    · exact h₁₂ rfl
  have hdisj₂ : Disjoint ({r₃} : Set ℕ) {r₂} := Set.disjoint_singleton.mpr h₂₃.symm
  rw [degreeAvoidingTreeCount_eq_factorial_mul_coeff_exp_sub ℝ {r₁, r₂, r₃} hn, htriple,
    degreePowerSeries_union_disjoint ℝ hdisj₁, degreePowerSeries_union_disjoint ℝ hdisj₂,
    degreePowerSeries_singleton ℝ hr₃, degreePowerSeries_singleton ℝ hr₂,
    degreePowerSeries_singleton ℝ hr₁, ← sub_sub, ← sub_sub, coeff_sub_C_mul_X_pow_pow,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  by_cases hk₁ : (r₁ - 1) * k₁ ≤ n - 2
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hk₁).elim, coeff_sub_C_mul_X_pow_pow, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    by_cases hk₂ : (r₂ - 1) * k₂ ≤ n - 2 - (r₁ - 1) * k₁
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hk₂).elim, coeff_sub_C_mul_X_pow_pow, Finset.mul_sum,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₃ _ ↦ ?_
      by_cases hk₃ : (r₃ - 1) * k₃ ≤ n - 2 - (r₁ - 1) * k₁ - (r₂ - 1) * k₂
      · have hsum_le : (r₁ - 1) * k₁ + (r₂ - 1) * k₂ + (r₃ - 1) * k₃ ≤ n - 2 := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ (h hk₃).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hsum_le).elim, coeff_exp_pow,
          show n - 2 - (r₁ - 1) * k₁ - (r₂ - 1) * k₂ - (r₃ - 1) * k₃ =
            n - 2 - ((r₁ - 1) * k₁ + (r₂ - 1) * k₂ + (r₃ - 1) * k₃) by omega,
          pow_add, pow_add, one_div, mul_inv, mul_inv, inv_pow, inv_pow, inv_pow]
        ring
      · have hnot : ¬ ((r₁ - 1) * k₁ + (r₂ - 1) * k₂ + (r₃ - 1) * k₃ ≤ n - 2) := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hk₃ h).elim, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
        simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (hk₂ h).elim, mul_zero, mul_zero]
      symm
      refine Finset.sum_eq_zero fun k₃ _ ↦ ?_
      have hnot : ¬ ((r₁ - 1) * k₁ + (r₂ - 1) * k₂ + (r₃ - 1) * k₃ ≤ n - 2) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hk₁ h).elim, mul_zero]
    symm
    refine Finset.sum_eq_zero fun k₂ _ ↦ Finset.sum_eq_zero fun k₃ _ ↦ ?_
    have hnot : ¬ ((r₁ - 1) * k₁ + (r₂ - 1) * k₂ + (r₃ - 1) * k₃ ≤ n - 2) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]

/-! ### 5. Univariate Degree-Count Probability Generating Function and Moments -/

/-- Probability generating function (under the uniform distribution on all `n ^ (n - 2)` labeled
trees on `Fin n`) of the random variable counting vertices of degree `d`. -/
noncomputable def degreeCountPGF (n d : ℕ) (x : ℝ) : ℝ :=
  (∑ᶠ T : {T : SimpleGraph (Fin n) // T.IsTree},
    x ^ {v : Fin n | (T.1.neighborSet v).ncard = d}.ncard) / (n ^ (n - 2) : ℝ)

/-- Definitional unfolding of `degreeCountPGF`. -/
theorem degreeCountPGF_def (n d : ℕ) (x : ℝ) :
    degreeCountPGF n d x =
      (∑ᶠ T : {T : SimpleGraph (Fin n) // T.IsTree},
        x ^ {v : Fin n | (T.1.neighborSet v).ncard = d}.ncard) / (n ^ (n - 2) : ℝ) := by
  rfl

/-- `Fintype`-sum representation of `degreeCountPGF`. -/
theorem degreeCountPGF_eq_sum (n d : ℕ) (x : ℝ)
    [Fintype {T : SimpleGraph (Fin n) // T.IsTree}] :
    degreeCountPGF n d x =
      (∑ T : {T : SimpleGraph (Fin n) // T.IsTree},
        x ^ {v : Fin n | (T.1.neighborSet v).ncard = d}.ncard) / (n ^ (n - 2) : ℝ) := by
  rw [degreeCountPGF_def, finsum_eq_sum_of_fintype]

/-- **Univariate degree-count PGF generating-function formula.** For `2 ≤ n`, `1 ≤ d`, and `x : ℝ`,
`degreeCountPGF n d x` equals `((n - 2)! / n ^ (n - 2)) * [X ^ (n - 2)] ((exp ℝ +
((x - 1) / (d - 1)!) * X ^ (d - 1)) ^ n)`. -/
theorem degreeCountPGF_eq_factorial_div_pow_mul_coeff {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (x : ℝ) :
    degreeCountPGF n d x =
      ((n - 2).factorial : ℝ) / (n ^ (n - 2) : ℝ) *
        PowerSeries.coeff (n - 2)
          ((PowerSeries.exp ℝ +
            PowerSeries.C ((x - 1) / ((d - 1).factorial : ℝ)) *
              PowerSeries.X ^ (d - 1)) ^ n) := by
  let g : ℕ → ℝ := fun i ↦ if i = d then x else 1
  have htree : ∀ T : SimpleGraph (Fin n),
      treeWeight g T = x ^ {v : Fin n | (T.neighborSet v).ncard = d}.ncard := by
    intro T
    rw [treeWeight_def]
    simp only [g, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
    rw [show {v : Fin n | (T.neighborSet v).ncard = d} =
        ↑(Finset.univ.filter fun v : Fin n ↦ (T.neighborSet v).ncard = d) by ext v; simp,
      Set.ncard_coe_finset]
  have hser : weightedDegreeSeries ℝ g =
      PowerSeries.exp ℝ +
        PowerSeries.C ((x - 1) / ((d - 1).factorial : ℝ)) * PowerSeries.X ^ (d - 1) := by
    ext k
    rw [coeff_weightedDegreeSeries, map_add, PowerSeries.coeff_exp, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, one_div, map_inv₀, map_natCast]
    by_cases hk : k = d - 1
    · subst hk
      have hkd : d - 1 + 1 = d := Nat.sub_add_cancel hd
      simp only [g, hkd, ↓reduceIte]
      ring
    · have hne : k + 1 ≠ d := by omega
      simp only [g, hne, hk, ↓reduceIte, mul_one, mul_zero, add_zero]
  rw [degreeCountPGF_def]
  have hcongr : (∑ᶠ T : {T : SimpleGraph (Fin n) // T.IsTree},
      x ^ {v : Fin n | (T.1.neighborSet v).ncard = d}.ncard) =
        ∑ᶠ T : {T : SimpleGraph (Fin n) // T.IsTree}, treeWeight g T.1 :=
    finsum_congr fun T ↦ (htree T.1).symm
  rw [hcongr, finsum_treeWeight_eq_factorial_smul_coeff g hn, hser, nsmul_eq_mul]
  ring

private lemma mul_deriv_sum_pow {ι : Type*} (s : Finset ι) (c : ι → ℝ) (m : ι → ℕ) (D x : ℝ) :
    x * deriv (fun y : ℝ ↦ (∑ i ∈ s, c i * y ^ m i) / D) x =
      (∑ i ∈ s, (c i * (m i : ℝ)) * x ^ m i) / D := by
  have hd : HasDerivAt (fun y : ℝ ↦ (∑ i ∈ s, c i * y ^ m i) / D)
      ((∑ i ∈ s, c i * ((m i : ℝ) * x ^ (m i - 1))) / D) x := by
    simpa only [Finset.sum_apply] using
      (HasDerivAt.sum (u := s) fun i _ ↦ (hasDerivAt_pow (m i) x).const_mul (c i)).div_const D
  rw [hd.deriv, mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hi : m i with
  | zero => simp
  | succ l =>
    simp only [Nat.add_sub_cancel]
    rw [pow_succ']
    ring

private lemma iterate_mul_deriv_degreeCountPGF_eq (n d k : ℕ) :
    (fun (f : ℝ → ℝ) (x : ℝ) ↦ x * deriv f x)^[k] (degreeCountPGF n d) =
      fun x : ℝ ↦
        (∑ᶠ T : {T : SimpleGraph (Fin n) // T.IsTree},
          ({v : Fin n | (T.1.neighborSet v).ncard = d}.ncard : ℝ) ^ k *
            x ^ {v : Fin n | (T.1.neighborSet v).ncard = d}.ncard) / (n ^ (n - 2) : ℝ) := by
  classical
  let _ : Fintype {T : SimpleGraph (Fin n) // T.IsTree} := Fintype.ofFinite _
  let m (T : {T : SimpleGraph (Fin n) // T.IsTree}) : ℕ :=
    {v : Fin n | (T.1.neighborSet v).ncard = d}.ncard
  have hrew : ∀ c : {T : SimpleGraph (Fin n) // T.IsTree} → ℝ,
      (fun x : ℝ ↦ (∑ᶠ T : {T : SimpleGraph (Fin n) // T.IsTree}, c T * x ^ m T) /
        (n ^ (n - 2) : ℝ)) =
      (fun x : ℝ ↦ (∑ T : {T : SimpleGraph (Fin n) // T.IsTree}, c T * x ^ m T) /
        (n ^ (n - 2) : ℝ)) := by
    intro c
    ext x
    rw [finsum_eq_sum_of_fintype]
  induction k with
  | zero =>
    ext x
    simp [degreeCountPGF_def]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, hrew, hrew]
    ext x
    rw [mul_deriv_sum_pow]
    congr 1

/-- **Iterated Euler-derivative moment identity (`finsum` form).** For every `n, d, k : ℕ`,
applying the operator `f ↦ (x ↦ x * deriv f x)` `k` times to `degreeCountPGF n d` and evaluating
at `1` yields the `k`-th uniform moment of the degree-`d` vertex count. -/
theorem iterate_mul_deriv_degreeCountPGF_one (n d k : ℕ) :
    (fun (f : ℝ → ℝ) (x : ℝ) ↦ x * deriv f x)^[k] (degreeCountPGF n d) 1 =
      (∑ᶠ T : {T : SimpleGraph (Fin n) // T.IsTree},
        ({v : Fin n | (T.1.neighborSet v).ncard = d}.ncard : ℝ) ^ k) / (n ^ (n - 2) : ℝ) := by
  rw [iterate_mul_deriv_degreeCountPGF_eq]
  simp

/-- **Iterated Euler-derivative moment identity (`Fintype` sum form).** -/
theorem iterate_mul_deriv_degreeCountPGF_one_eq_sum (n d k : ℕ)
    [Fintype {T : SimpleGraph (Fin n) // T.IsTree}] :
    (fun (f : ℝ → ℝ) (x : ℝ) ↦ x * deriv f x)^[k] (degreeCountPGF n d) 1 =
      (∑ T : {T : SimpleGraph (Fin n) // T.IsTree},
        ({v : Fin n | (T.1.neighborSet v).ncard = d}.ncard : ℝ) ^ k) / (n ^ (n - 2) : ℝ) := by
  rw [iterate_mul_deriv_degreeCountPGF_one, finsum_eq_sum_of_fintype]

/-- **First-derivative expectation identity (`finsum` form).** Evaluating
`deriv (degreeCountPGF n d)` at `1` recovers the uniform expected number of degree-`d` vertices. -/
theorem deriv_degreeCountPGF_one (n d : ℕ) :
    deriv (degreeCountPGF n d) 1 =
      (∑ᶠ T : {T : SimpleGraph (Fin n) // T.IsTree},
        ({v : Fin n | (T.1.neighborSet v).ncard = d}.ncard : ℝ)) / (n ^ (n - 2) : ℝ) := by
  have h1 := iterate_mul_deriv_degreeCountPGF_one n d 1
  simpa using h1

/-- **First-derivative expectation identity (`Fintype` sum form).** -/
theorem deriv_degreeCountPGF_one_eq_sum (n d : ℕ)
    [Fintype {T : SimpleGraph (Fin n) // T.IsTree}] :
    deriv (degreeCountPGF n d) 1 =
      (∑ T : {T : SimpleGraph (Fin n) // T.IsTree},
        ({v : Fin n | (T.1.neighborSet v).ncard = d}.ncard : ℝ)) / (n ^ (n - 2) : ℝ) := by
  rw [deriv_degreeCountPGF_one, finsum_eq_sum_of_fintype]

/-! ### 6. Concrete Small-`n` Benchmarks and Counterexamples -/

/-- On `Fin 2`, there is `1` labeled tree with vertex degrees in `{1}`. -/
theorem degreeRestrictedTreeCount_singleton_one_two :
    degreeRestrictedTreeCount {1} 2 = 1 := by
  apply Nat.cast_injective (R := ℚ)
  rw [degreeRestrictedTreeCount_eq_factorial_mul_coeff ℚ {1} (by omega),
    degreePowerSeries_singleton ℚ (by omega)]
  simp

/-- On `Fin 3`, there are `0` labeled trees avoiding vertex degree `2` (every `3`-vertex tree is a
path whose midpoint has degree `2`). -/
theorem degreeAvoidingTreeCount_singleton_two_three :
    degreeAvoidingTreeCount {2} 3 = 0 := by
  apply Nat.cast_injective (R := ℝ)
  rw [degreeAvoidingTreeCount_singleton_eq_sum (by omega) (by omega)]
  norm_num [Finset.sum_range_succ, Nat.choose]

/-- **Counterexample at `(r, n) = (2, 3)` for the unshifted singleton display formula.** On
`Fin 3` avoiding degree `2` (`2 ≤ r`, `2 ≤ n`), `degreeAvoidingTreeCount {2} 3 = 0`, whereas the
sum using `r` in place of `r - 1` in the upper limit `⌊(n - 2) / r⌋` and exponent/factorial index
`n - 2 - r * k` evaluates to `3`. -/
theorem degreeAvoidingTreeCount_singleton_two_three_ne_unshifted_sum :
    (degreeAvoidingTreeCount {2} 3 : ℝ) = 0 ∧
      (∑ k ∈ Finset.range ((3 - 2) / 2 + 1),
        (-1 : ℝ) ^ k * ((3 : ℕ).choose k : ℝ) * (1 / ((2 - 1).factorial : ℝ) ^ k) *
          (((3 - 2).factorial : ℝ) * ((3 - k : ℕ) : ℝ) ^ (3 - 2 - 2 * k) /
            ((3 - 2 - 2 * k).factorial : ℝ))) = 3 ∧
      (degreeAvoidingTreeCount {2} 3 : ℝ) ≠
        ∑ k ∈ Finset.range ((3 - 2) / 2 + 1),
          (-1 : ℝ) ^ k * ((3 : ℕ).choose k : ℝ) * (1 / ((2 - 1).factorial : ℝ) ^ k) *
            (((3 - 2).factorial : ℝ) * ((3 - k : ℕ) : ℝ) ^ (3 - 2 - 2 * k) /
              ((3 - 2 - 2 * k).factorial : ℝ)) := by
  rw [degreeAvoidingTreeCount_singleton_two_three]
  norm_num [Finset.sum_range_succ, Nat.choose]

/-- On `Fin 4`, there are `4` labeled trees avoiding vertex degree `2` (the `4` labeled stars
`K_{1,3}`). -/
theorem degreeAvoidingTreeCount_singleton_two_four :
    degreeAvoidingTreeCount {2} 4 = 4 := by
  apply Nat.cast_injective (R := ℝ)
  rw [degreeAvoidingTreeCount_singleton_eq_sum (by omega) (by omega)]
  norm_num [Finset.sum_range_succ, Nat.choose]

/-- **Counterexample at `(r, n) = (2, 4)` for the unshifted singleton display formula.** On
`Fin 4` avoiding degree `2`, `degreeAvoidingTreeCount {2} 4 = 4`, whereas the unshifted `r * k`
sum evaluates to `8`. -/
theorem degreeAvoidingTreeCount_singleton_two_four_ne_unshifted_sum :
    (degreeAvoidingTreeCount {2} 4 : ℝ) = 4 ∧
      (∑ k ∈ Finset.range ((4 - 2) / 2 + 1),
        (-1 : ℝ) ^ k * ((4 : ℕ).choose k : ℝ) * (1 / ((2 - 1).factorial : ℝ) ^ k) *
          (((4 - 2).factorial : ℝ) * ((4 - k : ℕ) : ℝ) ^ (4 - 2 - 2 * k) /
            ((4 - 2 - 2 * k).factorial : ℝ))) = 8 ∧
      (degreeAvoidingTreeCount {2} 4 : ℝ) ≠
        ∑ k ∈ Finset.range ((4 - 2) / 2 + 1),
          (-1 : ℝ) ^ k * ((4 : ℕ).choose k : ℝ) * (1 / ((2 - 1).factorial : ℝ) ^ k) *
            (((4 - 2).factorial : ℝ) * ((4 - k : ℕ) : ℝ) ^ (4 - 2 - 2 * k) /
              ((4 - 2 - 2 * k).factorial : ℝ)) := by
  rw [degreeAvoidingTreeCount_singleton_two_four]
  norm_num [Finset.sum_range_succ]

/-- On `Fin 4`, there are `12` labeled trees avoiding vertex degree `3` (the `12` labeled paths
`P_4`). -/
theorem degreeAvoidingTreeCount_singleton_three_four :
    degreeAvoidingTreeCount {3} 4 = 12 := by
  apply Nat.cast_injective (R := ℝ)
  rw [degreeAvoidingTreeCount_singleton_eq_sum (by omega) (by omega)]
  norm_num [Finset.sum_range_succ]

private lemma ncard_neighborSet_le_pred {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (G.neighborSet v).ncard ≤ n - 1 := by
  have hsub : G.neighborSet v ⊆ ↑(Finset.univ.erase v) := by
    intro w hw
    exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨(G.ne_of_adj hw).symm, Finset.mem_univ w⟩)
  calc
    (G.neighborSet v).ncard ≤ (↑(Finset.univ.erase v) : Set (Fin n)).ncard :=
      Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Finset.univ.erase v).card := Set.ncard_coe_finset _
    _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      Fintype.card_fin]

/-- On `Fin 4`, there are `4` labeled trees whose vertex degrees all belong to `{1, 3}` (the `4`
labeled stars `K_{1,3}`). -/
theorem degreeRestrictedTreeCount_one_three_four :
    degreeRestrictedTreeCount {1, 3} 4 = 4 := by
  have hset : degreeRestrictedTreeSet {1, 3} 4 = degreeAvoidingTreeSet {2} 4 := by
    have _ : Nontrivial (Fin 4) := by infer_instance
    ext T
    simp only [mem_degreeRestrictedTreeSet, mem_degreeAvoidingTreeSet, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine and_congr_right fun hT ↦ forall_congr' fun v ↦ ?_
    have hlo := hT.pos_ncard_neighborSet v
    have hhi := ncard_neighborSet_le_pred T v
    omega
  rw [degreeRestrictedTreeCount_def, hset, ← degreeAvoidingTreeCount_def,
    degreeAvoidingTreeCount_singleton_two_four]

/-- On `Fin 4`, there are `12` labeled trees whose vertex degrees all belong to `{1, 2}` (the `12`
labeled paths `P_4`). -/
theorem degreeRestrictedTreeCount_one_two_four :
    degreeRestrictedTreeCount {1, 2} 4 = 12 := by
  have hset : degreeRestrictedTreeSet {1, 2} 4 = degreeAvoidingTreeSet {3} 4 := by
    have _ : Nontrivial (Fin 4) := by infer_instance
    ext T
    simp only [mem_degreeRestrictedTreeSet, mem_degreeAvoidingTreeSet, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine and_congr_right fun hT ↦ forall_congr' fun v ↦ ?_
    have hlo := hT.pos_ncard_neighborSet v
    have hhi := ncard_neighborSet_le_pred T v
    omega
  rw [degreeRestrictedTreeCount_def, hset, ← degreeAvoidingTreeCount_def,
    degreeAvoidingTreeCount_singleton_three_four]

end Papers.arxiv_2201_07326
