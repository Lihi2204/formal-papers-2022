module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
K. Mahesh Krishna, "C*-algebraic Gauss-Lucas Theorem and C*-algebraic Sendov's Conjecture",
arXiv:2203.06916, https://arxiv.org/abs/2203.06916 (DOI: 10.26117/2079-6641-2026-54-1-56-63).
Original paper copyright (c) 2022 K. Mahesh Krishna, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4, with formal counterexamples and positive refinements
for Conjectures 2.4-2.5; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.Analysis.Complex.SendovConjecture
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Topology.ContinuousMap.ContinuousSqrt
public import Papers.arxiv_2203_06916.Defs

import PaperLib.Analysis.BanachAlgebra.ComplexStableRank
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# $C^*$-Algebraic Sendov's Conjecture: Degree-2 Proof, Positive Refinement, and Refutation

This module formalizes the Sendov-type conjectures and degree-$2$ theorem from
K. Mahesh Krishna, *C*-algebraic Gauss-Lucas Theorem and C*-algebraic Sendov's Conjecture
(`SENDOV.tex`, `arXiv:2203.06916`), together with a positive
refinement on finite-dimensional commutative $C^*$-algebras $\mathbb{C}^{\iota}$ and an explicit
degree-$3$ monodromy refutation on $C([0, 1], \mathbb{C})$:

1. **Formal conjecture statements and bridge**:
   `Papers.arxiv_2203_06916.CommCStarSendovConjectureAt`,
   `Papers.arxiv_2203_06916.CommCStarSendovConjecture` (Conjecture 2.4),
   `Papers.arxiv_2203_06916.CStarSendovConjectureAt`,
   `Papers.arxiv_2203_06916.CStarSendovConjecture` (Conjecture 2.5), and their equivalence
   `Papers.arxiv_2203_06916.commCStarSendovConjectureAt_iff_cstarSendovConjectureAt` whenever the
   unit group is dense. Classical Sendov's conjecture (Conjecture 1.1) is reused from
   `Polynomial.SendovConjectureAt` / `Polynomial.SendovConjecture`.
2. **Unconditional degree-$2$ theorem**: parallelogram-type operator inequalities
   `Papers.arxiv_2203_06916.mul_star_add_le_two_mul_add` and
   `Papers.arxiv_2203_06916.mul_star_sub_le_two_mul_add`, the explicit midpoint theorem
   `Papers.arxiv_2203_06916.cstar_sendov_degree_two`, and the instances
   `Papers.arxiv_2203_06916.cstarSendovConjectureAt_two` and
   `Papers.arxiv_2203_06916.commCStarSendovConjectureAt_two`.
3. **Positive refinement on $\mathbb{C}^{\iota}$**: conditional transfer from classical Sendov's
   conjecture to finite-dimensional commutative $C^*$-algebras `ι → ℂ`
   (`Papers.arxiv_2203_06916.cstarSendovConjectureAt_pi_complex_of_sendovConjectureAt`,
   `Papers.arxiv_2203_06916.commCStarSendovConjectureAt_pi_complex_of_sendovConjectureAt`,
   `Papers.arxiv_2203_06916.cstarSendovConjecture_pi_complex_of_sendovConjecture`,
   `Papers.arxiv_2203_06916.commCStarSendovConjecture_pi_complex_of_sendovConjecture`).
4. **Degree-$3$ refutation on $C([0, 1], \mathbb{C})$**: explicit rational polynomial families
   $a_0, a_1, a_2 \in C([0, 1], \mathbb{C})$ with unit-disc roots and global unit-disc positive
   $C^*$-convex-combination critical points $b_0, b_1 \in C([0, 1], \mathbb{C})$ whose two branches
   remain separated across $[0, 1]$ while neither global branch remains in
   $\overline{\mathbb{D}^*(a_0, 1)}$, yielding
   `Papers.arxiv_2203_06916.not_cstarSendovConjectureAt_three_continuousMap_unitInterval`,
   `Papers.arxiv_2203_06916.not_commCStarSendovConjectureAt_three_continuousMap_unitInterval`,
   `Papers.arxiv_2203_06916.not_cstarSendovConjecture_continuousMap_unitInterval`, and
   `Papers.arxiv_2203_06916.not_commCStarSendovConjecture_continuousMap_unitInterval`.

## Main declarations

* `Papers.arxiv_2203_06916.CommCStarSendovConjectureAt`,
  `Papers.arxiv_2203_06916.CommCStarSendovConjecture`,
  `Papers.arxiv_2203_06916.CStarSendovConjectureAt`,
  `Papers.arxiv_2203_06916.CStarSendovConjecture`,
  `Papers.arxiv_2203_06916.commCStarSendovConjectureAt_iff_cstarSendovConjectureAt`.
* `Papers.arxiv_2203_06916.mul_star_add_le_two_mul_add`,
  `Papers.arxiv_2203_06916.mul_star_sub_le_two_mul_add`,
  `Papers.arxiv_2203_06916.cstar_sendov_degree_two`,
  `Papers.arxiv_2203_06916.cstarSendovConjectureAt_two`,
  `Papers.arxiv_2203_06916.commCStarSendovConjectureAt_two`,
  `Papers.arxiv_2203_06916.cstarSendovConjectureAt_two_cstarMatrix`.
* `Papers.arxiv_2203_06916.cstarSendovConjectureAt_pi_complex_of_sendovConjectureAt`,
  `Papers.arxiv_2203_06916.commCStarSendovConjectureAt_pi_complex_of_sendovConjectureAt`,
  `Papers.arxiv_2203_06916.cstarSendovConjecture_pi_complex_of_sendovConjecture`,
  `Papers.arxiv_2203_06916.commCStarSendovConjecture_pi_complex_of_sendovConjecture`.
* `Papers.arxiv_2203_06916.not_cstarSendovConjectureAt_three_continuousMap_unitInterval`,
  `Papers.arxiv_2203_06916.not_commCStarSendovConjectureAt_three_continuousMap_unitInterval`,
  `Papers.arxiv_2203_06916.not_cstarSendovConjecture_continuousMap_unitInterval`,
  `Papers.arxiv_2203_06916.not_commCStarSendovConjecture_continuousMap_unitInterval`.

## Source correspondence

* `SENDOV.tex`:
  - Conjecture 1.1: reused from `Polynomial.SendovConjectureAt` and `Polynomial.SendovConjecture`.
  - Conjecture 2.4: `Papers.arxiv_2203_06916.CommCStarSendovConjectureAt`,
    `Papers.arxiv_2203_06916.CommCStarSendovConjecture` (refuted in general at $n = 3$ on
    $C([0, 1], \mathbb{C})$ by
    `Papers.arxiv_2203_06916.not_commCStarSendovConjectureAt_three_continuousMap_unitInterval`).
  - Conjecture 2.5: `Papers.arxiv_2203_06916.CStarSendovConjectureAt`,
    `Papers.arxiv_2203_06916.CStarSendovConjecture` (refuted in general at $n = 3$ on
    $C([0, 1], \mathbb{C})$ by
    `Papers.arxiv_2203_06916.not_cstarSendovConjectureAt_three_continuousMap_unitInterval`).
  - Theorem 2.6 (lines 180--201): `Papers.arxiv_2203_06916.mul_star_add_le_two_mul_add`,
    `Papers.arxiv_2203_06916.mul_star_sub_le_two_mul_add`,
    `Papers.arxiv_2203_06916.cstar_sendov_degree_two`,
    `Papers.arxiv_2203_06916.cstarSendovConjectureAt_two`,
    `Papers.arxiv_2203_06916.commCStarSendovConjectureAt_two`.
-/

@[expose] public section

namespace Papers.arxiv_2203_06916

/-! ### 1. Statements of the $C^*$-Algebraic Sendov Conjectures -/

section ConjectureStatements

/-- **Commutative $C^*$-algebraic Sendov's conjecture at degree $n$**: for every $n$-tuple of roots
$a_0, \dots, a_{n-1} \in \overline{\mathbb{D}^*(0, 1)}$ in a unital commutative $C^*$-algebra $A$,
if the $C^*$-algebraic derivative of $z \mapsto \prod_{i=0}^{n-1} (z - a_i)$ admits $n - 1$ roots
$b_0, \dots, b_{n-2} \in \overline{\mathbb{D}^*(0, 1)}$ each expressible as a positive
$C^*$-convex combination of $a$, then for each $j$ there exists a zero $b$ of that
$C^*$-algebraic derivative in $\overline{\mathbb{D}^*(a_j, 1)}$. -/
def CommCStarSendovConjectureAt (A : Type*) [CommCStarAlgebra A] [PartialOrder A]
    (n : ℕ) : Prop :=
  ∀ a : Fin n → A, (∀ j, a j ∈ cstarClosedDisc 0 1) →
    (∃ b : Fin (n - 1) → A,
      (∀ k, cstarDeriv (fun z ↦ (∏ i : Fin n, (Polynomial.X - Polynomial.C (a i))).eval z)
              (b k) = 0) ∧
      (∀ k, b k ∈ cstarClosedDisc 0 1) ∧
      (∀ k, IsPosConvexComb a (b k))) →
    ∀ j : Fin n, ∃ b : A,
      cstarDeriv (fun z ↦ (∏ i : Fin n, (Polynomial.X - Polynomial.C (a i))).eval z) b = 0 ∧
      b ∈ cstarClosedDisc (a j) 1

/-- Unfolding equation for `CommCStarSendovConjectureAt`. -/
lemma commCStarSendovConjectureAt_def (A : Type*) [CommCStarAlgebra A] [PartialOrder A]
    (n : ℕ) :
    CommCStarSendovConjectureAt A n =
      (∀ a : Fin n → A, (∀ j, a j ∈ cstarClosedDisc 0 1) →
        (∃ b : Fin (n - 1) → A,
          (∀ k, cstarDeriv (fun z ↦ (∏ i : Fin n, (Polynomial.X - Polynomial.C (a i))).eval z)
                  (b k) = 0) ∧
          (∀ k, b k ∈ cstarClosedDisc 0 1) ∧
          (∀ k, IsPosConvexComb a (b k))) →
        ∀ j : Fin n, ∃ b : A,
          cstarDeriv (fun z ↦ (∏ i : Fin n, (Polynomial.X - Polynomial.C (a i))).eval z) b = 0 ∧
          b ∈ cstarClosedDisc (a j) 1) :=
  rfl

/-- Characterization of `CommCStarSendovConjectureAt`. -/
@[simp, grind =]
lemma commCStarSendovConjectureAt_iff (A : Type*) [CommCStarAlgebra A] [PartialOrder A]
    (n : ℕ) :
    CommCStarSendovConjectureAt A n ↔
      ∀ a : Fin n → A, (∀ j, a j ∈ cstarClosedDisc 0 1) →
        (∃ b : Fin (n - 1) → A,
          (∀ k, cstarDeriv (fun z ↦ (∏ i : Fin n, (Polynomial.X - Polynomial.C (a i))).eval z)
                  (b k) = 0) ∧
          (∀ k, b k ∈ cstarClosedDisc 0 1) ∧
          (∀ k, IsPosConvexComb a (b k))) →
        ∀ j : Fin n, ∃ b : A,
          cstarDeriv (fun z ↦ (∏ i : Fin n, (Polynomial.X - Polynomial.C (a i))).eval z) b = 0 ∧
          b ∈ cstarClosedDisc (a j) 1 :=
  Iff.rfl

/-- **Commutative $C^*$-algebraic Sendov's conjecture**: whenever the unit group of a unital
commutative $C^*$-algebra $A$ is dense, `CommCStarSendovConjectureAt A n` holds for all degrees
$n \ge 2$. -/
def CommCStarSendovConjecture (A : Type*) [CommCStarAlgebra A] [PartialOrder A] : Prop :=
  Dense {u : A | IsUnit u} → ∀ n : ℕ, 2 ≤ n → CommCStarSendovConjectureAt A n

/-- Unfolding equation for `CommCStarSendovConjecture`. -/
lemma commCStarSendovConjecture_def (A : Type*) [CommCStarAlgebra A] [PartialOrder A] :
    CommCStarSendovConjecture A =
      (Dense {u : A | IsUnit u} → ∀ n : ℕ, 2 ≤ n → CommCStarSendovConjectureAt A n) :=
  rfl

/-- Characterization of `CommCStarSendovConjecture`. -/
@[simp, grind =]
lemma commCStarSendovConjecture_iff (A : Type*) [CommCStarAlgebra A] [PartialOrder A] :
    CommCStarSendovConjecture A ↔
      (Dense {u : A | IsUnit u} → ∀ n : ℕ, 2 ≤ n → CommCStarSendovConjectureAt A n) :=
  Iff.rfl

/-- **$C^*$-algebraic Sendov's conjecture at degree $n$**: for every $n$-tuple of roots
$a_0, \dots, a_{n-1} \in \overline{\mathbb{D}^*(0, 1)}$ in a unital $C^*$-algebra $A$, if the
ordered noncommutative derivative `noncommRootProdDeriv a` admits $n - 1$ roots
$b_0, \dots, b_{n-2} \in \overline{\mathbb{D}^*(0, 1)}$ each expressible as a positive
$C^*$-convex combination of $a$, then for each $j$ there exists a zero $b$ of
`noncommRootProdDeriv a` in $\overline{\mathbb{D}^*(a_j, 1)}$. -/
def CStarSendovConjectureAt (A : Type*) [CStarAlgebra A] [PartialOrder A] (n : ℕ) : Prop :=
  ∀ a : Fin n → A, (∀ j, a j ∈ cstarClosedDisc 0 1) →
    (∃ b : Fin (n - 1) → A,
      (∀ k, noncommRootProdDeriv a (b k) = 0) ∧
      (∀ k, b k ∈ cstarClosedDisc 0 1) ∧
      (∀ k, IsPosConvexComb a (b k))) →
    ∀ j : Fin n, ∃ b : A, noncommRootProdDeriv a b = 0 ∧ b ∈ cstarClosedDisc (a j) 1

/-- Unfolding equation for `CStarSendovConjectureAt`. -/
lemma cstarSendovConjectureAt_def (A : Type*) [CStarAlgebra A] [PartialOrder A] (n : ℕ) :
    CStarSendovConjectureAt A n =
      (∀ a : Fin n → A, (∀ j, a j ∈ cstarClosedDisc 0 1) →
        (∃ b : Fin (n - 1) → A,
          (∀ k, noncommRootProdDeriv a (b k) = 0) ∧
          (∀ k, b k ∈ cstarClosedDisc 0 1) ∧
          (∀ k, IsPosConvexComb a (b k))) →
        ∀ j : Fin n, ∃ b : A, noncommRootProdDeriv a b = 0 ∧ b ∈ cstarClosedDisc (a j) 1) :=
  rfl

/-- Characterization of `CStarSendovConjectureAt`. -/
@[simp, grind =]
lemma cstarSendovConjectureAt_iff (A : Type*) [CStarAlgebra A] [PartialOrder A] (n : ℕ) :
    CStarSendovConjectureAt A n ↔
      ∀ a : Fin n → A, (∀ j, a j ∈ cstarClosedDisc 0 1) →
        (∃ b : Fin (n - 1) → A,
          (∀ k, noncommRootProdDeriv a (b k) = 0) ∧
          (∀ k, b k ∈ cstarClosedDisc 0 1) ∧
          (∀ k, IsPosConvexComb a (b k))) →
        ∀ j : Fin n, ∃ b : A, noncommRootProdDeriv a b = 0 ∧ b ∈ cstarClosedDisc (a j) 1 :=
  Iff.rfl

/-- **$C^*$-algebraic Sendov's conjecture**: `CStarSendovConjectureAt A n` holds for all degrees
$n \ge 2$. -/
def CStarSendovConjecture (A : Type*) [CStarAlgebra A] [PartialOrder A] : Prop :=
  ∀ n : ℕ, 2 ≤ n → CStarSendovConjectureAt A n

/-- Unfolding equation for `CStarSendovConjecture`. -/
lemma cstarSendovConjecture_def (A : Type*) [CStarAlgebra A] [PartialOrder A] :
    CStarSendovConjecture A = (∀ n : ℕ, 2 ≤ n → CStarSendovConjectureAt A n) :=
  rfl

/-- Characterization of `CStarSendovConjecture`. -/
@[simp, grind =]
lemma cstarSendovConjecture_iff (A : Type*) [CStarAlgebra A] [PartialOrder A] :
    CStarSendovConjecture A ↔ ∀ n : ℕ, 2 ≤ n → CStarSendovConjectureAt A n :=
  Iff.rfl

/-- On a unital commutative $C^*$-algebra with dense unit group, the commutative and general
$C^*$-algebraic Sendov conjectures at degree $n$ are equivalent. -/
theorem commCStarSendovConjectureAt_iff_cstarSendovConjectureAt {A : Type*} [CommCStarAlgebra A]
    [PartialOrder A] (hdense : Dense {u : A | IsUnit u}) (n : ℕ) :
    CommCStarSendovConjectureAt A n ↔ CStarSendovConjectureAt A n := by
  rw [commCStarSendovConjectureAt_iff, cstarSendovConjectureAt_iff]
  simp_rw [cstarDeriv_polynomial_eval hdense, ← noncommRootProdDeriv_eq_eval_derivative]

end ConjectureStatements

/-! ### 2. Unconditional Degree-2 Theorem -/

section DegreeTwo

private lemma mul_star_add_add_mul_star_sub {A : Type*} [Ring A] [StarRing A] (a b : A) :
    (a + b) * star (a + b) + (a - b) * star (a - b) = 2 * (a * star a + b * star b) := by
  rw [star_add, star_sub, mul_add, add_mul, add_mul, mul_sub, sub_mul, sub_mul, two_mul]
  abel

/-- Parallelogram-type operator inequality $(a + b)(a + b)^* \le 2(aa^* + bb^*)$ in any unital
ordered $C^*$-algebra. -/
theorem mul_star_add_le_two_mul_add {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (a b : A) :
    (a + b) * star (a + b) ≤ 2 * (a * star a + b * star b) := by
  rw [← mul_star_add_add_mul_star_sub a b]
  exact le_add_of_nonneg_right (mul_star_self_nonneg (a - b))

/-- Parallelogram-type operator inequality $(a - b)(a - b)^* \le 2(aa^* + bb^*)$ in any unital
ordered $C^*$-algebra. -/
theorem mul_star_sub_le_two_mul_add {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (a b : A) :
    (a - b) * star (a - b) ≤ 2 * (a * star a + b * star b) := by
  rw [← mul_star_add_add_mul_star_sub a b]
  exact le_add_of_nonneg_left (mul_star_self_nonneg (a + b))

private lemma half_smul_mul_star_le_one {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {x : A} (hx : x * star x ≤ 2 * ((1 : A) + 1)) :
    ((2⁻¹ : ℂ) • x) * star ((2⁻¹ : ℂ) • x) ≤ 1 := by
  let u : A := (2⁻¹ : ℝ) • (1 : A)
  have hle : u * (x * star x) * star u ≤ u * (2 * ((1 : A) + 1)) * star u :=
    star_right_conjugate_le_conjugate hx u
  have hstar_u : star u = u := by
    simp only [u, star_smul, star_trivial, star_one]
  have hlhs : u * (x * star x) * star u = ((2⁻¹ : ℂ) • x) * star ((2⁻¹ : ℂ) • x) := by
    have hu_eq : u = (2⁻¹ : ℂ) • (1 : A) := by
      dsimp only [u]
      rw [← Complex.coe_smul]
      norm_num
    rw [hstar_u, hu_eq, star_smul]
    have hstar_half : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofNat]
    rw [hstar_half]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have hrhs : u * (2 * ((1 : A) + 1)) * star u = 1 := by
    have h4 : (2 : A) * ((1 : A) + 1) = (4 : ℝ) • (1 : A) := by
      rw [← Algebra.algebraMap_eq_smul_one, map_ofNat]
      norm_num
    rw [hstar_u, h4]
    simp only [u, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
    norm_num
  rwa [hlhs, hrhs] at hle

/-- Degree-$2$ $C^*$-algebraic Sendov theorem: for any $a, b \in \overline{\mathbb{D}^*(0, 1)}$
in a unital ordered $C^*$-algebra $A$, the midpoint $m = \frac{1}{2}(a + b)$ is a root of the
noncommutative derivative of $(z - a)(z - b)$, is a positive $C^*$-convex combination of $a$ and
$b$, and belongs to $\overline{\mathbb{D}^*(0, 1)} \cap \overline{\mathbb{D}^*(a, 1)} \cap
\overline{\mathbb{D}^*(b, 1)}$. -/
theorem cstar_sendov_degree_two {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {a b : A} (ha : a ∈ cstarClosedDisc 0 1) (hb : b ∈ cstarClosedDisc 0 1) :
    let m : A := (2⁻¹ : ℂ) • (a + b)
    noncommRootProdDeriv ![a, b] m = 0 ∧
      IsPosConvexComb ![a, b] m ∧
      m ∈ cstarClosedDisc 0 1 ∧
      m ∈ cstarClosedDisc a 1 ∧
      m ∈ cstarClosedDisc b 1 := by
  have ha' : a * star a ≤ 1 := by
    simpa only [mem_cstarClosedDisc_one_iff, sub_zero] using ha
  have hb' : b * star b ≤ 1 := by
    simpa only [mem_cstarClosedDisc_one_iff, sub_zero] using hb
  have hsum : 2 * (a * star a + b * star b) ≤ 2 * ((1 : A) + 1) := by
    rw [two_mul, two_mul]
    exact add_le_add (add_le_add ha' hb') (add_le_add ha' hb')
  have h2m : (2 : A) * ((2⁻¹ : ℂ) • (a + b)) = a + b := by
    have h2 : (2 : A) = (2 : ℂ) • (1 : A) := by
      rw [← Algebra.algebraMap_eq_smul_one, map_ofNat]
    rw [h2, smul_mul_assoc, one_mul, smul_smul]
    norm_num
  have hma : (2⁻¹ : ℂ) • (a + b) - a = (2⁻¹ : ℂ) • (b - a) := by
    have h1 : a = (2⁻¹ : ℂ) • (a + a) := by
      rw [← two_smul ℂ a, smul_smul]
      norm_num
    conv_lhs => rhs; rw [h1]
    rw [← smul_sub]
    congr 1
    abel
  have hmb : (2⁻¹ : ℂ) • (a + b) - b = (2⁻¹ : ℂ) • (a - b) := by
    have h1 : b = (2⁻¹ : ℂ) • (b + b) := by
      rw [← two_smul ℂ b, smul_smul]
      norm_num
    conv_lhs => rhs; rw [h1]
    rw [← smul_sub]
    congr 1
    abel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [noncommRootProdDeriv_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2m, sub_self]
  · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using
      isPosConvexComb_two_midpoint ![a, b]
  · rw [mem_cstarClosedDisc_one_iff, sub_zero]
    exact half_smul_mul_star_le_one ((mul_star_add_le_two_mul_add a b).trans hsum)
  · rw [mem_cstarClosedDisc_one_iff, hma]
    have hba : (b - a) * star (b - a) ≤ 2 * (a * star a + b * star b) := by
      rw [add_comm (a * star a)]
      exact mul_star_sub_le_two_mul_add b a
    exact half_smul_mul_star_le_one (hba.trans hsum)
  · rw [mem_cstarClosedDisc_one_iff, hmb]
    exact half_smul_mul_star_le_one ((mul_star_sub_le_two_mul_add a b).trans hsum)

/-- The general $C^*$-algebraic Sendov property `CStarSendovConjectureAt A 2` holds unconditionally
in every unital ordered $C^*$-algebra. -/
theorem cstarSendovConjectureAt_two (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : CStarSendovConjectureAt A 2 := by
  rw [cstarSendovConjectureAt_iff]
  intro a ha _ j
  have ha_eq : ![a 0, a 1] = a := by
    ext i
    fin_cases i <;> rfl
  obtain ⟨hderiv, _, _, hm0, hm1⟩ := cstar_sendov_degree_two (ha 0) (ha 1)
  rw [ha_eq] at hderiv
  fin_cases j
  · exact ⟨(2⁻¹ : ℂ) • (a 0 + a 1), hderiv, hm0⟩
  · exact ⟨(2⁻¹ : ℂ) • (a 0 + a 1), hderiv, hm1⟩

/-- The commutative $C^*$-algebraic Sendov property `CommCStarSendovConjectureAt A 2` holds
unconditionally in every unital ordered commutative $C^*$-algebra with dense unit group. -/
theorem commCStarSendovConjectureAt_two (A : Type*) [CommCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (hdense : Dense {u : A | IsUnit u}) :
    CommCStarSendovConjectureAt A 2 :=
  (commCStarSendovConjectureAt_iff_cstarSendovConjectureAt hdense 2).mpr
    (cstarSendovConjectureAt_two A)

section NoncommutativeWitness

open scoped ComplexOrder

/-- Noncommutative intended-domain witness: `CStarSendovConjectureAt` holds at degree $2$ on the
matrix $C^*$-algebra `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem cstarSendovConjectureAt_two_cstarMatrix :
    CStarSendovConjectureAt (CStarMatrix (Fin 2) (Fin 2) ℂ) 2 :=
  cstarSendovConjectureAt_two (CStarMatrix (Fin 2) (Fin 2) ℂ)

end NoncommutativeWitness

end DegreeTwo

/-! ### 3. Positive Refinement on Finite-Dimensional Commutative $C^*$-Algebras
$\mathbb{C}^{\iota}$ -/

section FiniteDimCommutative

open scoped ComplexOrder

private lemma mem_cstarClosedDisc_one_pi_complex_iff {ι : Type*} [Fintype ι] {a z : ι → ℂ} :
    z ∈ cstarClosedDisc a 1 ↔ ∀ x : ι, ‖z x - a x‖ ≤ 1 := by
  rw [mem_cstarClosedDisc_one_iff, Pi.le_def]
  refine forall_congr' fun x ↦ ?_
  change (z x - a x) * star (z x - a x) ≤ 1 ↔ ‖z x - a x‖ ≤ 1
  rw [← mem_cstarClosedDisc_one_iff, mem_cstarClosedDisc_one_iff_norm_le_one]

private lemma noncommRootProdDeriv_pi_apply {ι : Type*} {n : ℕ} (a : Fin n → ι → ℂ)
    (b : ι → ℂ) (x : ι) :
    noncommRootProdDeriv a b x =
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (a i x))).derivative.eval (b x) := by
  rw [noncommRootProdDeriv_eq_eval_derivative, eval_derivative_prod_X_sub_C,
    eval_derivative_prod_X_sub_C]
  simp only [Finset.sum_apply, Finset.prod_apply, Pi.sub_apply]

/-- Positive refinement of `CStarSendovConjectureAt` at degree $n$ on any finite-dimensional
commutative $C^*$-algebra $\mathbb{C}^{\iota}$, conditional on classical Sendov's conjecture at
degree $n$. -/
theorem cstarSendovConjectureAt_pi_complex_of_sendovConjectureAt {ι : Type*} [Fintype ι] {n : ℕ}
    (hS : Polynomial.SendovConjectureAt n) : CStarSendovConjectureAt (ι → ℂ) n := by
  rw [cstarSendovConjectureAt_iff]
  intro a ha _ j
  have hcoord : ∀ x : ι, ∃ w : ℂ,
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (a i x))).derivative.eval w = 0 ∧
        ‖w - a j x‖ ≤ 1 := by
    intro x
    let p : Polynomial ℂ := ∏ i : Fin n, (Polynomial.X - Polynomial.C (a i x))
    have hp_monic : p.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (a i x)
    have hp_deg : p.natDegree = n := by
      simp [p]
    have hp_roots : p.HasUnitDiskRoots :=
      (Polynomial.hasUnitDiskRoots_prod_X_sub_C_iff Finset.univ (fun i ↦ a i x)).mpr
        fun i _ ↦ by
          simpa only [Pi.zero_apply, sub_zero] using
            (mem_cstarClosedDisc_one_pi_complex_iff.mp (ha i)) x
    have hp_j : p.IsRoot (a j x) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    obtain ⟨w, hw_root, hw_norm⟩ := hS p hp_monic hp_deg hp_roots (a j x) hp_j
    exact ⟨w, hw_root, hw_norm⟩
  choose b hb_root hb_norm using hcoord
  refine ⟨b, ?_, mem_cstarClosedDisc_one_pi_complex_iff.mpr hb_norm⟩
  ext x
  rw [noncommRootProdDeriv_pi_apply]
  exact hb_root x

/-- Positive refinement of `CommCStarSendovConjectureAt` at degree $n$ on any finite-dimensional
commutative $C^*$-algebra $\mathbb{C}^{\iota}$, conditional on classical Sendov's conjecture at
degree $n$. -/
theorem commCStarSendovConjectureAt_pi_complex_of_sendovConjectureAt {ι : Type*} [Fintype ι]
    {n : ℕ} (hS : Polynomial.SendovConjectureAt n) :
    CommCStarSendovConjectureAt (ι → ℂ) n :=
  (commCStarSendovConjectureAt_iff_cstarSendovConjectureAt
    (Ring.hasTopStableRankOne_iff.mp Ring.hasTopStableRankOne_pi_complex) n).mpr
    (cstarSendovConjectureAt_pi_complex_of_sendovConjectureAt hS)

/-- Classical Sendov's conjecture implies `CStarSendovConjecture` on every finite-dimensional
commutative $C^*$-algebra $\mathbb{C}^{\iota}$. -/
theorem cstarSendovConjecture_pi_complex_of_sendovConjecture {ι : Type*} [Fintype ι]
    (hS : Polynomial.SendovConjecture) : CStarSendovConjecture (ι → ℂ) := by
  rw [cstarSendovConjecture_iff]
  intro n hn
  exact cstarSendovConjectureAt_pi_complex_of_sendovConjectureAt
    ((Polynomial.sendovConjecture_iff_forall_at.mp hS) n hn)

/-- Classical Sendov's conjecture implies `CommCStarSendovConjecture` on every finite-dimensional
commutative $C^*$-algebra $\mathbb{C}^{\iota}$. -/
theorem commCStarSendovConjecture_pi_complex_of_sendovConjecture {ι : Type*} [Fintype ι]
    (hS : Polynomial.SendovConjecture) : CommCStarSendovConjecture (ι → ℂ) := by
  rw [commCStarSendovConjecture_iff]
  intro _ n hn
  exact commCStarSendovConjectureAt_pi_complex_of_sendovConjectureAt
    ((Polynomial.sendovConjecture_iff_forall_at.mp hS) n hn)

end FiniteDimCommutative

/-! ### 4. Degree-3 Monodromy Refutation on $C([0, 1], \mathbb{C})$ -/

section Counterexample

open scoped ComplexOrder

private noncomputable def ceM (t : ℝ) : ℂ :=
  ((1 / 2 - 3 / 4 * t : ℝ) : ℂ) + ((-3 / 4 * t : ℝ) : ℂ) * Complex.I

private noncomputable def ceN (t : ℝ) : ℂ :=
  ((3 / 2 - 5 / 4 * t : ℝ) : ℂ) + ((1 / 4 + 3 / 4 * t : ℝ) : ℂ) * Complex.I

private noncomputable def ceU (t : ℝ) : ℂ :=
  (ceN t ^ 2 + 2 * ceM t * ceN t - 3 * ceM t ^ 2) / 2

private noncomputable def ceV (t : ℝ) : ℂ :=
  2 * ceM t * ceN t

private noncomputable def ceS (t : ℝ) : ℂ :=
  (ceN t ^ 2 + 3 * ceM t ^ 2) / 2

private noncomputable def ceA0 : C(unitInterval, ℂ) :=
  ContinuousMap.const unitInterval (1 : ℂ)

private noncomputable def ceA1 : C(unitInterval, ℂ) where
  toFun t := 1 - ceU (t : ℝ)
  continuous_toFun := by unfold ceU ceN ceM; fun_prop

private noncomputable def ceA2 : C(unitInterval, ℂ) where
  toFun t := 1 - ceV (t : ℝ)
  continuous_toFun := by unfold ceV ceN ceM; fun_prop

private noncomputable def ceA : Fin 3 → C(unitInterval, ℂ) :=
  ![ceA0, ceA1, ceA2]

private noncomputable def ceB0 : C(unitInterval, ℂ) where
  toFun t := (3 - ceU (t : ℝ) - ceV (t : ℝ) + ceS (t : ℝ)) / 3
  continuous_toFun := by unfold ceU ceV ceS ceN ceM; fun_prop

private noncomputable def ceB1 : C(unitInterval, ℂ) where
  toFun t := (3 - ceU (t : ℝ) - ceV (t : ℝ) - ceS (t : ℝ)) / 3
  continuous_toFun := by unfold ceU ceV ceS ceN ceM; fun_prop

private noncomputable def ceB : Fin 2 → C(unitInterval, ℂ) :=
  ![ceB0, ceB1]

private lemma ceU_sq_sub_mul_add_sq (t : ℝ) :
    ceU t ^ 2 - ceU t * ceV t + ceV t ^ 2 = ceS t ^ 2 := by
  unfold ceU ceV ceS
  ring

private lemma ceDeriv_factor (t : unitInterval) (z : ℂ) :
    (z - ceA 1 t) * (z - ceA 2 t) + (z - ceA 0 t) * (z - ceA 2 t) +
        (z - ceA 0 t) * (z - ceA 1 t) =
      3 * (z - ceB 0 t) * (z - ceB 1 t) := by
  change (z - (1 - ceU (t : ℝ))) * (z - (1 - ceV (t : ℝ))) +
      (z - 1) * (z - (1 - ceV (t : ℝ))) + (z - 1) * (z - (1 - ceU (t : ℝ))) =
    3 * (z - (3 - ceU (t : ℝ) - ceV (t : ℝ) + ceS (t : ℝ)) / 3) *
      (z - (3 - ceU (t : ℝ) - ceV (t : ℝ) - ceS (t : ℝ)) / 3)
  have hs := ceU_sq_sub_mul_add_sq (t : ℝ)
  linear_combination (-1 / 3 : ℂ) * hs

private lemma noncommRootProdDeriv_ceA_apply (b : C(unitInterval, ℂ)) (t : unitInterval) :
    noncommRootProdDeriv ceA b t = 3 * (b t - ceB 0 t) * (b t - ceB 1 t) := by
  rw [noncommRootProdDeriv_eq_eval_derivative, eval_derivative_prod_X_sub_C]
  rw [Fin.sum_univ_three]
  have h0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have h1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have h2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  rw [h0, h1, h2]
  simp only [Finset.prod_pair (show (1 : Fin 3) ≠ 2 by decide),
    Finset.prod_pair (show (0 : Fin 3) ≠ 2 by decide),
    Finset.prod_pair (show (0 : Fin 3) ≠ 1 by decide),
    ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.sub_apply]
  exact ceDeriv_factor t (b t)

private lemma noncommRootProdDeriv_ceA_ceB (k : Fin 2) :
    noncommRootProdDeriv ceA (ceB k) = 0 := by
  ext t
  rw [noncommRootProdDeriv_ceA_apply, ContinuousMap.zero_apply]
  fin_cases k
  · simp
  · simp

private lemma norm_le_one_of_one_sub_normSq_nonneg {z : ℂ} (h : 0 ≤ 1 - Complex.normSq z) :
    ‖z‖ ≤ 1 := by
  have hsq : ‖z‖ ^ 2 ≤ 1 := by
    rw [Complex.sq_norm]
    linarith
  exact (sq_le_one_iff₀ (norm_nonneg z)).mp hsq

private lemma ceA_mem_disc (j : Fin 3) : ceA j ∈ cstarClosedDisc 0 1 := by
  rw [mem_cstarClosedDisc_one_continuousMap_iff]
  intro t
  rw [ContinuousMap.zero_apply, sub_zero]
  set x : ℝ := (t : ℝ)
  have hx0 : 0 ≤ x := t.2.1
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr t.2.2
  fin_cases j
  · change ‖(1 : ℂ)‖ ≤ 1
    simp
  · refine norm_le_one_of_one_sub_normSq_nonneg ?_
    change 0 ≤ 1 - Complex.normSq (1 - ceU x)
    have hbern : 1 - Complex.normSq (1 - ceU x) =
        (543 / 1024 : ℝ) * (1 - x) ^ 4 + (887 / 256 : ℝ) * (1 - x) ^ 3 * x +
          (173 / 512 : ℝ) * (1 - x) ^ 2 * x ^ 2 + (1767 / 256 : ℝ) * (1 - x) * x ^ 3 +
          (447 / 1024 : ℝ) * x ^ 4 := by
      simp only [ceU, ceN, ceM, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, sq, Complex.one_re, Complex.one_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [hbern]
    positivity
  · refine norm_le_one_of_one_sub_normSq_nonneg ?_
    change 0 ≤ 1 - Complex.normSq (1 - ceV x)
    have hbern : 1 - Complex.normSq (1 - ceV x) =
        (11 / 16 : ℝ) * (1 - x) ^ 5 + (15 / 2 : ℝ) * (1 - x) ^ 4 * x +
          (207 / 32 : ℝ) * (1 - x) ^ 3 * x ^ 2 + (91 / 32 : ℝ) * (1 - x) ^ 2 * x ^ 3 +
          (105 / 32 : ℝ) * (1 - x) * x ^ 4 + (3 / 32 : ℝ) * x ^ 5 := by
      simp only [ceV, ceN, ceM, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [hbern]
    positivity

private lemma ceM_ne_zero (t : unitInterval) : ceM (t : ℝ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [ceM, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.zero_im] at hre him
  linarith

private lemma ceN_ne_zero (t : unitInterval) : ceN (t : ℝ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [ceN, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.zero_im] at him
  linarith [t.2.1]

private lemma ceN_sub_ceM_ne_zero (t : unitInterval) : ceN (t : ℝ) - ceM (t : ℝ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [ceN, ceM, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im] at him
  linarith [t.2.1]

private lemma ceN_add_three_ceM_ne_zero (t : unitInterval) :
    ceN (t : ℝ) + 3 * ceM (t : ℝ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [ceN, ceM, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.zero_re, Complex.zero_im] at hre him
  linarith

private lemma ceN_add_ceM_ne_zero (t : unitInterval) : ceN (t : ℝ) + ceM (t : ℝ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [ceN, ceM, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.zero_im] at him
  linarith

private lemma ceN_sub_three_ceM_ne_zero (t : unitInterval) :
    ceN (t : ℝ) - 3 * ceM (t : ℝ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [ceN, ceM, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.zero_im] at him
  linarith [t.2.1]

private lemma ceU_ne_zero (t : unitInterval) : ceU (t : ℝ) ≠ 0 := by
  have hfac : ceU (t : ℝ) = (ceN (t : ℝ) - ceM (t : ℝ)) * (ceN (t : ℝ) + 3 * ceM (t : ℝ)) / 2 := by
    unfold ceU
    ring
  rw [hfac]
  exact div_ne_zero (mul_ne_zero (ceN_sub_ceM_ne_zero t) (ceN_add_three_ceM_ne_zero t))
    two_ne_zero

private lemma ceV_ne_zero (t : unitInterval) : ceV (t : ℝ) ≠ 0 := by
  unfold ceV
  exact mul_ne_zero (mul_ne_zero two_ne_zero (ceM_ne_zero t)) (ceN_ne_zero t)

private lemma ceU_sub_ceV_ne_zero (t : unitInterval) : ceU (t : ℝ) - ceV (t : ℝ) ≠ 0 := by
  have hfac : ceU (t : ℝ) - ceV (t : ℝ) =
      (ceN (t : ℝ) + ceM (t : ℝ)) * (ceN (t : ℝ) - 3 * ceM (t : ℝ)) / 2 := by
    unfold ceU ceV
    ring
  rw [hfac]
  exact div_ne_zero (mul_ne_zero (ceN_add_ceM_ne_zero t) (ceN_sub_three_ceM_ne_zero t))
    two_ne_zero

private lemma ceB_sub_ceA_ne_zero (k : Fin 2) (j : Fin 3) (t : unitInterval) :
    ceB k t - ceA j t ≠ 0 := by
  intro hsub
  have hbeq : ceB k t = ceA j t := sub_eq_zero.mp hsub
  have h0 : (ceB k t - ceA 1 t) * (ceB k t - ceA 2 t) +
      (ceB k t - ceA 0 t) * (ceB k t - ceA 2 t) +
      (ceB k t - ceA 0 t) * (ceB k t - ceA 1 t) = 0 := by
    rw [ceDeriv_factor]
    fin_cases k <;> simp
  fin_cases j
  · rw [show ceB k t = ceA 0 t from hbeq] at h0
    have hprod : ceU (t : ℝ) * ceV (t : ℝ) = 0 := by
      have h1 : ceA 0 t - ceA 1 t = ceU (t : ℝ) := by
        change (1 : ℂ) - (1 - ceU (t : ℝ)) = ceU (t : ℝ)
        ring
      have h2 : ceA 0 t - ceA 2 t = ceV (t : ℝ) := by
        change (1 : ℂ) - (1 - ceV (t : ℝ)) = ceV (t : ℝ)
        ring
      simpa only [sub_self, zero_mul, add_zero, h1, h2] using h0
    exact mul_ne_zero (ceU_ne_zero t) (ceV_ne_zero t) hprod
  · rw [show ceB k t = ceA 1 t from hbeq] at h0
    have hprod : ceU (t : ℝ) * (ceU (t : ℝ) - ceV (t : ℝ)) = 0 := by
      have h1 : ceA 1 t - ceA 0 t = -ceU (t : ℝ) := by
        change (1 - ceU (t : ℝ)) - 1 = -ceU (t : ℝ)
        ring
      have h2 : ceA 1 t - ceA 2 t = -(ceU (t : ℝ) - ceV (t : ℝ)) := by
        change (1 - ceU (t : ℝ)) - (1 - ceV (t : ℝ)) = -(ceU (t : ℝ) - ceV (t : ℝ))
        ring
      simpa only [sub_self, zero_mul, mul_zero, zero_add, add_zero, h1, h2, neg_mul_neg] using h0
    exact mul_ne_zero (ceU_ne_zero t) (ceU_sub_ceV_ne_zero t) hprod
  · rw [show ceB k t = ceA 2 t from hbeq] at h0
    have hprod : ceV (t : ℝ) * (ceU (t : ℝ) - ceV (t : ℝ)) = 0 := by
      have h1 : ceA 2 t - ceA 0 t = -ceV (t : ℝ) := by
        change (1 - ceV (t : ℝ)) - 1 = -ceV (t : ℝ)
        ring
      have h2 : ceA 2 t - ceA 1 t = ceU (t : ℝ) - ceV (t : ℝ) := by
        change (1 - ceV (t : ℝ)) - (1 - ceU (t : ℝ)) = ceU (t : ℝ) - ceV (t : ℝ)
        ring
      have hneg : -(ceV (t : ℝ) * (ceU (t : ℝ) - ceV (t : ℝ))) = 0 := by
        simpa only [sub_self, mul_zero, zero_add, h1, h2, neg_mul] using h0
      exact neg_eq_zero.mp hneg
    exact mul_ne_zero (ceV_ne_zero t) (ceU_sub_ceV_ne_zero t) hprod

private lemma ceB_isPosConvexComb_and_mem_disc (k : Fin 2) :
    IsPosConvexComb ceA (ceB k) ∧ ceB k ∈ cstarClosedDisc 0 1 := by
  let d : Fin 3 → unitInterval → ℝ := fun j t ↦ Complex.normSq (ceB k t - ceA j t)
  have hd_pos : ∀ j t, 0 < d j t := fun j t ↦
    Complex.normSq_pos.mpr (ceB_sub_ceA_ne_zero k j t)
  have hd_cont : ∀ j, Continuous (d j) := fun j ↦
    Complex.continuous_normSq.comp ((ceB k).continuous.sub (ceA j).continuous)
  let W : unitInterval → ℝ := fun t ↦ ∑ j : Fin 3, (d j t)⁻¹
  have hW_pos : ∀ t, 0 < W t := fun t ↦
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hd_pos j t)) Finset.univ_nonempty
  have hW_cont : Continuous W := by
    have hW_eq : W = fun t ↦ (d 0 t)⁻¹ + (d 1 t)⁻¹ + (d 2 t)⁻¹ := by
      ext t
      exact Fin.sum_univ_three _
    rw [hW_eq]
    exact (((hd_cont 0).inv₀ fun t ↦ (hd_pos 0 t).ne').add
      ((hd_cont 1).inv₀ fun t ↦ (hd_pos 1 t).ne')).add
      ((hd_cont 2).inv₀ fun t ↦ (hd_pos 2 t).ne')
  let r : Fin 3 → unitInterval → ℝ := fun j t ↦ (d j t)⁻¹ / W t
  have hr_nonneg : ∀ j t, 0 ≤ r j t := fun j t ↦
    div_nonneg (inv_nonneg.mpr (hd_pos j t).le) (hW_pos t).le
  have hr_sum : ∀ t, ∑ j : Fin 3, r j t = 1 := fun t ↦ by
    dsimp only [r]
    rw [← Finset.sum_div]
    exact div_self (hW_pos t).ne'
  let ω : Fin 3 → C(unitInterval, ℂ) := fun j ↦
    ⟨fun t ↦ ((r j t : ℝ) : ℂ),
      Complex.continuous_ofReal.comp
        (((hd_cont j).inv₀ fun t ↦ (hd_pos j t).ne').div hW_cont fun t ↦ (hW_pos t).ne')⟩
  have hsum_inv : ∀ t : unitInterval, ∑ j : Fin 3, (ceB k t - ceA j t)⁻¹ = 0 := by
    intro t
    have h0 : (ceB k t - ceA 1 t) * (ceB k t - ceA 2 t) +
        (ceB k t - ceA 0 t) * (ceB k t - ceA 2 t) +
        (ceB k t - ceA 0 t) * (ceB k t - ceA 1 t) = 0 := by
      rw [ceDeriv_factor]
      fin_cases k <;> simp
    have hne0 := ceB_sub_ceA_ne_zero k 0 t
    have hne1 := ceB_sub_ceA_ne_zero k 1 t
    have hne2 := ceB_sub_ceA_ne_zero k 2 t
    rw [Fin.sum_univ_three]
    field_simp
    linear_combination h0
  have hcomb_pt : ∀ t : unitInterval, ceB k t = ∑ j : Fin 3, ((r j t : ℝ) : ℂ) * ceA j t := by
    intro t
    have hconj : ∑ j : Fin 3, (((d j t)⁻¹ : ℝ) : ℂ) * (ceB k t - ceA j t) = 0 := by
      have hstar := congrArg star (hsum_inv t)
      rw [star_zero, star_sum] at hstar
      refine Eq.trans ?_ hstar
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.inv_def, ← Complex.star_def, star_mul, star_star, Complex.star_def,
        Complex.conj_ofReal, Complex.ofReal_inv]
    have hsplit : ((W t : ℝ) : ℂ) * ceB k t -
        ∑ j : Fin 3, (((d j t)⁻¹ : ℝ) : ℂ) * ceA j t = 0 := by
      have hexp : ∑ j : Fin 3, (((d j t)⁻¹ : ℝ) : ℂ) * (ceB k t - ceA j t) =
          (∑ j : Fin 3, (((d j t)⁻¹ : ℝ) : ℂ)) * ceB k t -
            ∑ j : Fin 3, (((d j t)⁻¹ : ℝ) : ℂ) * ceA j t := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      have hW_eq : (∑ j : Fin 3, (((d j t)⁻¹ : ℝ) : ℂ)) = ((W t : ℝ) : ℂ) := by
        dsimp only [W]
        push_cast
        rfl
      rw [← hW_eq, ← hexp]
      exact hconj
    have hmul_eq : ((W t : ℝ) : ℂ) * ceB k t = ∑ j : Fin 3, (((d j t)⁻¹ : ℝ) : ℂ) * ceA j t :=
      sub_eq_zero.mp hsplit
    have hW_ne : ((W t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hW_pos t).ne'
    calc ceB k t
        = ((W t : ℝ) : ℂ)⁻¹ * (((W t : ℝ) : ℂ) * ceB k t) := (inv_mul_cancel_left₀ hW_ne _).symm
      _ = ((W t : ℝ) : ℂ)⁻¹ * ∑ j : Fin 3, (((d j t)⁻¹ : ℝ) : ℂ) * ceA j t := by rw [hmul_eq]
      _ = ∑ j : Fin 3, ((r j t : ℝ) : ℂ) * ceA j t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [r]
        push_cast
        ring
  refine ⟨⟨ω, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    rw [ContinuousMap.le_def]
    intro t
    exact Complex.nonneg_iff.mpr ⟨hr_nonneg j t, rfl⟩
  · ext t
    rw [Fin.sum_univ_three]
    have hpt := hcomb_pt t
    rw [Fin.sum_univ_three] at hpt
    exact hpt.trans rfl
  · ext t
    rw [Fin.sum_univ_three, ContinuousMap.add_apply, ContinuousMap.add_apply,
      ContinuousMap.one_apply]
    have hs := hr_sum t
    rw [Fin.sum_univ_three] at hs
    change ((r 0 t : ℝ) : ℂ) + ((r 1 t : ℝ) : ℂ) + ((r 2 t : ℝ) : ℂ) = 1
    exact_mod_cast hs
  · rw [mem_cstarClosedDisc_one_continuousMap_iff]
    intro t
    rw [ContinuousMap.zero_apply, sub_zero, hcomb_pt t]
    calc ‖∑ j : Fin 3, ((r j t : ℝ) : ℂ) * ceA j t‖
        ≤ ∑ j : Fin 3, ‖((r j t : ℝ) : ℂ) * ceA j t‖ := norm_sum_le _ _
      _ = ∑ j : Fin 3, r j t * ‖ceA j t‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nonneg j t)]
      _ ≤ ∑ j : Fin 3, r j t * 1 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have haj : ‖ceA j t‖ ≤ 1 := by
          simpa only [ContinuousMap.zero_apply, sub_zero] using
            (mem_cstarClosedDisc_one_continuousMap_iff.mp (ceA_mem_disc j)) t
        exact mul_le_mul_of_nonneg_left haj (hr_nonneg j t)
      _ = 1 := by simp only [mul_one, hr_sum t]

private lemma ceS_ne_zero (t : unitInterval) : ceS (t : ℝ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have him_eq : (ceS (t : ℝ)).im = 3 / 4 * ((t : ℝ) - 5 / 24) ^ 2 + 263 / 768 := by
    simp only [ceS, ceN, ceM, sq, Complex.div_ofNat_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [him_eq, Complex.zero_im] at him
  nlinarith [sq_nonneg ((t : ℝ) - 5 / 24)]

private lemma ceB0_ne_ceB1 (t : unitInterval) : ceB 0 t ≠ ceB 1 t := by
  intro h
  have hsub : ceB 0 t - ceB 1 t = 2 / 3 * ceS (t : ℝ) := by
    change (3 - ceU (t : ℝ) - ceV (t : ℝ) + ceS (t : ℝ)) / 3 -
        (3 - ceU (t : ℝ) - ceV (t : ℝ) - ceS (t : ℝ)) / 3 = 2 / 3 * ceS (t : ℝ)
    ring
  rw [sub_eq_zero.mpr h] at hsub
  have hs0 : ceS (t : ℝ) = 0 := by
    have hmul : (2 / 3 : ℂ) * ceS (t : ℝ) = 0 := hsub.symm
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  exact ceS_ne_zero t hs0

private lemma ceB_eq_of_deriv_eq_zero {b : C(unitInterval, ℂ)}
    (hb : noncommRootProdDeriv ceA b = 0) : b = ceB 0 ∨ b = ceB 1 := by
  have hpt : ∀ t : unitInterval, b t = ceB 0 t ∨ b t = ceB 1 t := by
    intro t
    have ht : noncommRootProdDeriv ceA b t = 0 := by
      rw [hb, ContinuousMap.zero_apply]
    rw [noncommRootProdDeriv_ceA_apply] at ht
    rcases mul_eq_zero.mp ht with h3 | h1
    · rcases mul_eq_zero.mp h3 with hthree | h0
      · exact absurd hthree (by norm_num)
      · exact Or.inl (sub_eq_zero.mp h0)
    · exact Or.inr (sub_eq_zero.mp h1)
  let S0 : Set unitInterval := {t | b t = ceB 0 t}
  let S1 : Set unitInterval := {t | b t = ceB 1 t}
  have hS0_closed : IsClosed S0 := isClosed_eq b.continuous (ceB 0).continuous
  have hS1_closed : IsClosed S1 := isClosed_eq b.continuous (ceB 1).continuous
  have hS0_eq_compl : S0 = S1ᶜ := by
    ext t
    simp only [S0, S1, Set.mem_ofPred_eq, Set.mem_compl_iff]
    refine ⟨fun h0 h1 ↦ ceB0_ne_ceB1 t (h0.symm.trans h1), fun hne ↦ (hpt t).resolve_right hne⟩
  have hS0_clopen : IsClopen S0 := ⟨hS0_closed, hS0_eq_compl ▸ hS1_closed.isOpen_compl⟩
  rcases isClopen_iff.mp hS0_clopen with hEmpty | hUniv
  · right
    ext t
    have hnot : t ∉ S0 := by rw [hEmpty]; exact Set.notMem_empty t
    exact (hpt t).resolve_left hnot
  · left
    ext t
    have hmem : t ∈ S0 := by rw [hUniv]; exact Set.mem_univ t
    exact hmem

private lemma ceB0_not_mem_disc_ceA0 : ceB 0 ∉ cstarClosedDisc (ceA 0) 1 := by
  rw [mem_cstarClosedDisc_one_continuousMap_iff]
  intro h
  have h1 : ‖ceB 0 1 - ceA 0 1‖ ≤ 1 := h 1
  have hsq : Complex.normSq (ceB 0 1 - ceA 0 1) ≤ 1 := by
    rw [← Complex.sq_norm]
    exact (sq_le_one_iff₀ (norm_nonneg _)).mpr h1
  have hval : Complex.normSq (ceB 0 1 - ceA 0 1) = 530 / 256 := by
    change Complex.normSq ((3 - ceU 1 - ceV 1 + ceS 1) / 3 - 1) = 530 / 256
    simp only [ceU, ceV, ceS, ceN, ceM, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, sq, Complex.one_re, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  linarith

private lemma ceB1_not_mem_disc_ceA0 : ceB 1 ∉ cstarClosedDisc (ceA 0) 1 := by
  rw [mem_cstarClosedDisc_one_continuousMap_iff]
  intro h
  have h0 : ‖ceB 1 0 - ceA 0 0‖ ≤ 1 := h 0
  have hsq : Complex.normSq (ceB 1 0 - ceA 0 0) ≤ 1 := by
    rw [← Complex.sq_norm]
    exact (sq_le_one_iff₀ (norm_nonneg _)).mpr h0
  have hval : Complex.normSq (ceB 1 0 - ceA 0 0) = 5365 / 2304 := by
    change Complex.normSq ((3 - ceU 0 - ceV 0 - ceS 0) / 3 - 1) = 5365 / 2304
    simp only [ceU, ceV, ceS, ceN, ceM, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, sq, Complex.one_re, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  linarith

/-- Formal refutation of `CStarSendovConjectureAt C(unitInterval, ℂ) 3` via a degree-$3$
monodromy obstruction on the unit interval. -/
theorem not_cstarSendovConjectureAt_three_continuousMap_unitInterval :
    ¬ CStarSendovConjectureAt C(unitInterval, ℂ) 3 := by
  rw [cstarSendovConjectureAt_iff]
  intro h
  have hcrit : ∃ b : Fin 2 → C(unitInterval, ℂ),
      (∀ k, noncommRootProdDeriv ceA (b k) = 0) ∧
      (∀ k, b k ∈ cstarClosedDisc 0 1) ∧
      (∀ k, IsPosConvexComb ceA (b k)) :=
    ⟨ceB, noncommRootProdDeriv_ceA_ceB,
      fun k ↦ (ceB_isPosConvexComb_and_mem_disc k).2,
      fun k ↦ (ceB_isPosConvexComb_and_mem_disc k).1⟩
  obtain ⟨b, hb_deriv, hb_disc⟩ := h ceA ceA_mem_disc hcrit 0
  rcases ceB_eq_of_deriv_eq_zero hb_deriv with rfl | rfl
  · exact ceB0_not_mem_disc_ceA0 hb_disc
  · exact ceB1_not_mem_disc_ceA0 hb_disc

/-- Formal refutation of `CommCStarSendovConjectureAt C(unitInterval, ℂ) 3`. -/
theorem not_commCStarSendovConjectureAt_three_continuousMap_unitInterval :
    ¬ CommCStarSendovConjectureAt C(unitInterval, ℂ) 3 := by
  have hdense : Dense {u : C(unitInterval, ℂ) | IsUnit u} :=
    Ring.hasTopStableRankOne_iff.mp Ring.hasTopStableRankOne_continuousMap_unitInterval_complex
  rw [commCStarSendovConjectureAt_iff_cstarSendovConjectureAt hdense 3]
  exact not_cstarSendovConjectureAt_three_continuousMap_unitInterval

/-- Formal refutation of `CStarSendovConjecture C(unitInterval, ℂ)`. -/
theorem not_cstarSendovConjecture_continuousMap_unitInterval :
    ¬ CStarSendovConjecture C(unitInterval, ℂ) := by
  rw [cstarSendovConjecture_iff]
  intro h
  exact not_cstarSendovConjectureAt_three_continuousMap_unitInterval (h 3 (by decide))

/-- Formal refutation of `CommCStarSendovConjecture C(unitInterval, ℂ)`. -/
theorem not_commCStarSendovConjecture_continuousMap_unitInterval :
    ¬ CommCStarSendovConjecture C(unitInterval, ℂ) := by
  rw [commCStarSendovConjecture_iff]
  intro h
  have hdense : Dense {u : C(unitInterval, ℂ) | IsUnit u} :=
    Ring.hasTopStableRankOne_iff.mp Ring.hasTopStableRankOne_continuousMap_unitInterval_complex
  exact not_commCStarSendovConjectureAt_three_continuousMap_unitInterval (h hdense 3 (by decide))

end Counterexample

end Papers.arxiv_2203_06916
