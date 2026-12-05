module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Damnjanović,
   "Assigned rational functions of a rooted tree", arXiv:2203.00090 (v1),
   https://arxiv.org/abs/2203.00090 (Appl. Math. Comput. Sci. 7 (2023) 1-16).
   Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.BalancedTree
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Spectral Properties of Anti-Factorial Trees

Formalizes Subsection 3.3 and the anti-factorial tree definition
from `main.tex` (`arXiv:2203.00090v1`): the anti-factorial trees
$\mathcal{A}_k$, their level cardinalities and Rojo–Soto multiplicity exponents, realization of the
balanced-tree recurrence polynomials via probabilists' Hermite polynomials `Polynomial.hermite`,
the Hermite characteristic polynomial factorization, the distinct real eigenvalue characterization,
and concrete low-order witnesses.

## Main declarations

- **Definition and tree structure**: `antifactorialBranching`, `antifactorialBranching_def`,
  `antifactorialBranching_apply`, `coe_antifactorialBranching`, `antifactorialTree`,
  `antifactorialTree_def`, `antifactorialTree_adj_iff`, `instDecidableRelAntifactorialTreeAdj`,
  `antifactorialTree_isTree`, `antifactorialTree_isBalancedTree`,
  `card_balancedTreeVertex_antifactorialTree`.
- **Level cardinalities and multiplicity exponents**:
  `levelCard_antifactorialBranching_mul_factorial`, `levelCard_antifactorialBranching`,
  `balancedTreeExp_antifactorialBranching_mul_factorial`, `balancedTreeExp_antifactorialBranching`,
  `balancedTreeExp_antifactorialBranching_one`, `balancedTreeActiveLevels_antifactorialBranching`,
  `balancedTreeActiveLevels_antifactorialBranching_one`.
- **Hermite recurrence realization & characteristic polynomial**:
  `balancedTreePoly_antifactorialBranching`, `balancedTreePoly_antifactorialBranching_real`,
  `charpoly_adjMatrix_of_isBalancedTree_antifactorial`, `charpoly_adjMatrix_antifactorialTree`,
  `charpoly_adjMatrix_antifactorialTree_real`.
- **Distinct real spectrum & concrete witnesses**:
  `range_adjEigenvalues_of_isBalancedTree_antifactorial`,
  `range_adjEigenvalues_of_isBalancedTree_antifactorial_one`,
  `range_adjEigenvalues_antifactorialTree`,
  `range_adjEigenvalues_antifactorialTree_hermiteℝ`, `range_adjEigenvalues_antifactorialTree_one`,
  `antifactorial_exp_ne_proof_typo_four_three`,
  `card_antifactorialTree_one`, `charpoly_adjMatrix_antifactorialTree_one`,
  `card_antifactorialTree_two`, `charpoly_adjMatrix_antifactorialTree_two`,
  `range_adjEigenvalues_antifactorialTree_two`, `card_antifactorialTree_three`,
  `charpoly_adjMatrix_antifactorialTree_three`, `range_adjEigenvalues_antifactorialTree_three`,
  `notMem_range_adjEigenvalues_antifactorialTree_three`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.00090v1`):
- Section 1 (lines 84–88), definition of $\mathcal{A}_k$: `antifactorialBranching`,
  `antifactorialTree`, `antifactorialTree_isTree`, `antifactorialTree_isBalancedTree`.
- Subsection 3.3 (, lines 891–912), Hermite recurrence Eq.
  `\eqref{hermite_realization}`: `balancedTreePoly_antifactorialBranching`,
  `balancedTreePoly_antifactorialBranching_real`.
- Theorem  (lines 914–936): `levelCard_antifactorialBranching`,
  `balancedTreeExp_antifactorialBranching`, `charpoly_adjMatrix_antifactorialTree`,
  `antifactorial_exp_ne_proof_typo_four_three`.
- Corollary 7 (lines 940–952, Eqs. `\eqref{sigma_antifact_2}`–`\eqref{sigma_antifact_1}`):
  `balancedTreeActiveLevels_antifactorialBranching`,
  `range_adjEigenvalues_of_isBalancedTree_antifactorial`,
  `range_adjEigenvalues_of_isBalancedTree_antifactorial_one`,
  `range_adjEigenvalues_antifactorialTree`, `range_adjEigenvalues_antifactorialTree_hermiteℝ`,
  `range_adjEigenvalues_antifactorialTree_one`.

## Formalization Notes

In `main.tex`, the final display of the proof of
`\eqref{antifactorial_p}` (line 933) prints denominator `(k-j)!` instead of `j!`, whereas the
theorem statement Eq. `\eqref{antifactorial_p}` (line 917) and the preceding step (line 932) use
the correct denominator `j!`. The formalization proves the exact identity with `j!` and records
the `k = 4, j = 3` discrepancy in `antifactorial_exp_ne_proof_typo_four_three`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2203_00090

open SimpleGraph

/-! ### 1. Definition and Tree Structure of Anti-Factorial Trees -/

section AntifactorialTreeDef

/-- Branching vector of the anti-factorial tree of order `k` (height `k - 1` for `1 ≤ k`),
assigning `k - 1 - j` children to every vertex at 0-indexed depth `j < k - 1` (i.e., `k - m`
children at 1-indexed level `m = j + 1`). -/
def antifactorialBranching (k : ℕ) : Fin (k - 1) → ℕ+ :=
  fun j ↦ ⟨k - 1 - j.val, by omega⟩

/-- Definitional expansion of `antifactorialBranching`. -/
theorem antifactorialBranching_def (k : ℕ) :
    antifactorialBranching k = fun j ↦ ⟨k - 1 - j.val, by omega⟩ := by rfl

/-- Evaluation of `antifactorialBranching` at a level index `j : Fin (k - 1)`. -/
@[simp, grind =]
theorem antifactorialBranching_apply (k : ℕ) (j : Fin (k - 1)) :
    antifactorialBranching k j = ⟨k - 1 - j.val, by omega⟩ := by rfl

/-- Integer-valued coercion of `antifactorialBranching k j`. -/
theorem coe_antifactorialBranching (k : ℕ) (j : Fin (k - 1)) :
    (antifactorialBranching k j : ℕ) = k - 1 - j.val := by rfl

/-- The canonical anti-factorial tree of order `k` (having `k` levels and height `k - 1` for
`1 ≤ k`), defined as the balanced tree with branching vector `antifactorialBranching k`. -/
def antifactorialTree (k : ℕ) :
    SimpleGraph (BalancedTreeVertex (k - 1) (antifactorialBranching k)) :=
  balancedTree (k - 1) (antifactorialBranching k)

/-- Definitional expansion of `antifactorialTree`. -/
theorem antifactorialTree_def (k : ℕ) :
    antifactorialTree k = balancedTree (k - 1) (antifactorialBranching k) := by rfl

/-- Decidable adjacency instance for `antifactorialTree`. -/
instance instDecidableRelAntifactorialTreeAdj (k : ℕ) :
    DecidableRel (antifactorialTree k).Adj :=
  inferInstanceAs (DecidableRel (balancedTree (k - 1) (antifactorialBranching k)).Adj)

/-- Adjacency characterization in `antifactorialTree k`: two vertices are adjacent iff
their levels differ by `1` and dividing the deeper vertex's index by `k - 1 - d` (where `d` is the
shallower level) recovers the shallower vertex's index. -/
@[simp, grind =]
theorem antifactorialTree_adj_iff {k : ℕ}
    {u v : BalancedTreeVertex (k - 1) (antifactorialBranching k)} :
    (antifactorialTree k).Adj u v ↔
      (∃ _ : v.level.val = u.level.val + 1,
        v.idx.val / (k - 1 - u.level.val) = u.idx.val) ∨
      (∃ _ : u.level.val = v.level.val + 1,
        u.idx.val / (k - 1 - v.level.val) = v.idx.val) := by
  rw [antifactorialTree_def, balancedTree_adj_iff]
  simp only [antifactorialBranching_apply, PNat.mk_coe]

/-- Every canonical anti-factorial tree `antifactorialTree k` is a tree. -/
theorem antifactorialTree_isTree (k : ℕ) : (antifactorialTree k).IsTree :=
  balancedTree_isTree (k - 1) (antifactorialBranching k)

/-- Every canonical anti-factorial tree `antifactorialTree k` rooted at
`SimpleGraph.balancedTreeRoot` is a balanced tree of height `k - 1` with branching vector
`antifactorialBranching k`. -/
theorem antifactorialTree_isBalancedTree (k : ℕ) :
    (antifactorialTree_isTree k).IsBalancedTree
      (balancedTreeRoot (k - 1) (antifactorialBranching k)) (k - 1) (antifactorialBranching k) :=
  IsTree.isBalancedTree_balancedTree (k - 1) (antifactorialBranching k)

end AntifactorialTreeDef

/-! ### 2. Level Cardinalities, Multiplicity Exponents, and Active Levels -/

section AntifactorialCounting

/-- Product identity for level cardinalities of `antifactorialBranching k`: for every
depth `m ≤ k - 1`, `levelCard (k - 1) (antifactorialBranching k) m * (k - 1 - m)! = (k - 1)!`. -/
theorem levelCard_antifactorialBranching_mul_factorial (k : ℕ) {m : ℕ} (hm : m ≤ k - 1) :
    levelCard (k - 1) (antifactorialBranching k) m * (k - 1 - m).factorial =
      (k - 1).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : m < k - 1 := Nat.lt_of_succ_le hm
    rw [levelCard_succ_of_lt hm1, antifactorialBranching_apply, PNat.mk_coe, mul_assoc,
      show (k - 1 - m) * (k - 1 - (m + 1)).factorial = (k - 1 - m).factorial by
        rw [show k - 1 - m = (k - 1 - (m + 1)) + 1 by omega, Nat.factorial_succ]]
    exact ih (Nat.le_of_succ_le hm)

private lemma factorial_sub_dvd_factorial (k m : ℕ) :
    (k - 1 - m).factorial ∣ (k - 1).factorial :=
  Nat.factorial_dvd_factorial (Nat.sub_le _ _)

/-- Exact level cardinality formula for `antifactorialBranching k`: at depth
`m ≤ k - 1`, there are `(k - 1)! / (k - 1 - m)!` vertices. -/
theorem levelCard_antifactorialBranching (k : ℕ) {m : ℕ} (hm : m ≤ k - 1) :
    levelCard (k - 1) (antifactorialBranching k) m =
      (k - 1).factorial / (k - 1 - m).factorial :=
  Nat.eq_div_of_mul_eq_left (Nat.factorial_pos _).ne'
    (levelCard_antifactorialBranching_mul_factorial k hm)

/-- Total vertex count of `antifactorialTree k` for `1 ≤ k`, expressed as the sum
`∑ m ∈ Finset.range k, (k - 1)! / (k - 1 - m)!`. -/
theorem card_balancedTreeVertex_antifactorialTree {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (BalancedTreeVertex (k - 1) (antifactorialBranching k)) =
      ∑ m ∈ Finset.range k, (k - 1).factorial / (k - 1 - m).factorial := by
  rw [card_balancedTreeVertex_eq_sum_range, show k - 1 + 1 = k by omega]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  exact levelCard_antifactorialBranching k (by rw [Finset.mem_range] at hm; omega)

/-- Product identity for the Rojo–Soto multiplicity exponent of `antifactorialBranching`
on `1 ≤ j ≤ k - 1`:
`balancedTreeExp (k - 1) (antifactorialBranching k) j * j! = (j - 1) * (k - 1)!`. -/
theorem balancedTreeExp_antifactorialBranching_mul_factorial (k : ℕ) {j : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) :
    balancedTreeExp (k - 1) (antifactorialBranching k) j * j.factorial =
      (j - 1) * (k - 1).factorial := by
  rw [balancedTreeExp_eq_mul hj1 hjk, antifactorialBranching_apply, PNat.mk_coe,
    show k - 1 - (k - 1 - j) = j by omega, mul_right_comm]
  have hmul := levelCard_antifactorialBranching_mul_factorial k (Nat.sub_le (k - 1) j)
  rw [show k - 1 - (k - 1 - j) = j by omega] at hmul
  rw [hmul, mul_comm]

private lemma factorial_dvd_pred_mul_factorial {k j : ℕ} (hj : j ≤ k - 1) :
    j.factorial ∣ (j - 1) * (k - 1).factorial :=
  dvd_mul_of_dvd_right (Nat.factorial_dvd_factorial hj) (j - 1)

/-- Closed formula for the Rojo–Soto multiplicity exponent of `antifactorialBranching`
on `1 ≤ j ≤ k - 1`:
`balancedTreeExp (k - 1) (antifactorialBranching k) j = (j - 1) * (k - 1)! / j!`. -/
theorem balancedTreeExp_antifactorialBranching (k : ℕ) {j : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) :
    balancedTreeExp (k - 1) (antifactorialBranching k) j =
      (j - 1) * (k - 1).factorial / j.factorial :=
  Nat.eq_div_of_mul_eq_left (Nat.factorial_pos j).ne'
    (balancedTreeExp_antifactorialBranching_mul_factorial k hj1 hjk)

/-- For `2 ≤ k`, the level-1 exponent `balancedTreeExp (k - 1) (antifactorialBranching k) 1`
vanishes. -/
@[simp]
theorem balancedTreeExp_antifactorialBranching_one {k : ℕ} (hk : 2 ≤ k) :
    balancedTreeExp (k - 1) (antifactorialBranching k) 1 = 0 := by
  rw [balancedTreeExp_antifactorialBranching k le_rfl (by omega), Nat.sub_self, zero_mul,
    Nat.zero_div]

/-- For `2 ≤ k`, the active polynomial levels of `antifactorialBranching k` are
precisely `Finset.Icc 2 k`. -/
theorem balancedTreeActiveLevels_antifactorialBranching {k : ℕ} (hk : 2 ≤ k) :
    balancedTreeActiveLevels (k - 1) (antifactorialBranching k) = Finset.Icc 2 k := by
  ext j
  rw [Finset.mem_Icc]
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simp
  · rcases lt_or_ge j k with hjk | hkj
    · have hjl : j ≤ k - 1 := by omega
      rw [mem_balancedTreeActiveLevels_iff_ne_one hj1 hjl, antifactorialBranching_apply,
        PNat.mk_coe, show k - 1 - (k - 1 - j) = j by omega]
      omega
    · rcases eq_or_lt_of_le hkj with hkj_eq | hgt
      · subst hkj_eq
        have hmem : (k - 1) + 1 ∈
            balancedTreeActiveLevels (k - 1) (antifactorialBranching k) :=
          succ_mem_balancedTreeActiveLevels (k - 1) (antifactorialBranching k)
        rw [show (k - 1) + 1 = k by omega] at hmem
        exact ⟨fun _ ↦ ⟨hk, le_rfl⟩, fun _ ↦ hmem⟩
      · simp only [mem_balancedTreeActiveLevels_iff]
        constructor <;> intro h <;> omega

/-- For `k = 1`, the active polynomial level set of `antifactorialBranching 1` is `{1}`. -/
theorem balancedTreeActiveLevels_antifactorialBranching_one :
    balancedTreeActiveLevels (1 - 1) (antifactorialBranching 1) = {1} := by
  ext j
  rw [mem_balancedTreeActiveLevels_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hj1, hjle, _⟩; omega
  · rintro rfl; simp

end AntifactorialCounting

/-! ### 3. Hermite Recurrence Realization and Characteristic Polynomial -/

section AntifactorialCharpoly

/-- Realization of the balanced-tree recurrence polynomials of an anti-factorial tree of order
`1 ≤ k` via probabilists' Hermite polynomials `Polynomial.hermite`. -/
theorem balancedTreePoly_antifactorialBranching (R : Type*) [CommRing R] (k : ℕ) {j : ℕ}
    (hk : 1 ≤ k) (hjk : j ≤ k) :
    balancedTreePoly R (k - 1) (antifactorialBranching k) j =
      (Polynomial.hermite j).map (Int.castRingHom R) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      have hn : n < k - 1 := by omega
      rw [balancedTreePoly_add_two R (k - 1) (antifactorialBranching k) hn,
        antifactorialBranching_apply, PNat.mk_coe, show k - 1 - (k - 1 - 1 - n) = n + 1 by omega,
        ih (n + 1) (by omega) (by omega), ih n (by omega) (by omega),
        Polynomial.hermite_add_two n, nsmul_eq_mul]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_add,
        Polynomial.map_natCast, Polynomial.map_one, map_add, map_natCast, map_one, Nat.cast_add,
        Nat.cast_one]

/-- Real specialization of `balancedTreePoly_antifactorialBranching`, identifying
`balancedTreePoly ℝ (k - 1) (antifactorialBranching k) j` with `TauCeti.hermiteℝ j` for `j ≤ k`.
-/
theorem balancedTreePoly_antifactorialBranching_real (k : ℕ) {j : ℕ}
    (hk : 1 ≤ k) (hjk : j ≤ k) :
    balancedTreePoly ℝ (k - 1) (antifactorialBranching k) j = TauCeti.hermiteℝ j := by
  rw [balancedTreePoly_antifactorialBranching ℝ k hk hjk]
  refine Polynomial.funext fun x ↦ ?_
  rw [TauCeti.eval_hermiteℝ, ← algebraMap_int_eq, Polynomial.eval_map_algebraMap]

/-- Characteristic polynomial factorization in terms of `Polynomial.hermite` for any finite balanced
tree `(G, hG, o)` of height `k - 1` and branching vector `antifactorialBranching k`
(`1 ≤ k`) over any commutative ring `R`. -/
theorem charpoly_adjMatrix_of_isBalancedTree_antifactorial {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {k : ℕ} (hk : 1 ≤ k)
    (hbal : hG.IsBalancedTree o (k - 1) (antifactorialBranching k)) (R : Type*) [CommRing R] :
    (G.adjMatrix R).charpoly =
      (Polynomial.hermite k).map (Int.castRingHom R) *
        ∏ j ∈ Finset.Ico 2 k,
          ((Polynomial.hermite j).map (Int.castRingHom R)) ^
            ((j - 1) * (k - 1).factorial / j.factorial) := by
  rw [charpoly_adjMatrix_of_isBalancedTree hG hbal R,
    Finset.prod_Icc_succ_top (by omega : 1 ≤ k - 1 + 1),
    balancedTreeExp_succ_self, pow_one, mul_comm, show k - 1 + 1 = k by omega,
    balancedTreePoly_antifactorialBranching R k hk le_rfl]
  congr 1
  rw [← Finset.Ico_add_one_right_eq_Icc, show k - 1 + 1 = k by omega]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
  · have hsplit : Finset.Ico 1 k = insert 1 (Finset.Ico 2 k) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp), balancedTreeExp_antifactorialBranching_one hk2,
      pow_zero, one_mul]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [balancedTreePoly_antifactorialBranching R k hk (by omega),
      balancedTreeExp_antifactorialBranching k (by omega) (by omega)]

/-- Characteristic polynomial factorization for the canonical anti-factorial tree
`antifactorialTree k` (`1 ≤ k`) over any commutative ring `R`, expressed in terms of
probabilists' Hermite polynomials `Polynomial.hermite`. -/
theorem charpoly_adjMatrix_antifactorialTree (k : ℕ) (hk : 1 ≤ k) (R : Type*) [CommRing R] :
    ((antifactorialTree k).adjMatrix R).charpoly =
      (Polynomial.hermite k).map (Int.castRingHom R) *
        ∏ j ∈ Finset.Ico 2 k,
          ((Polynomial.hermite j).map (Int.castRingHom R)) ^
            ((j - 1) * (k - 1).factorial / j.factorial) :=
  charpoly_adjMatrix_of_isBalancedTree_antifactorial
    (antifactorialTree_isTree k) hk (antifactorialTree_isBalancedTree k) R

/-- Real characteristic polynomial factorization for `antifactorialTree k` (`1 ≤ k`)
in terms of `TauCeti.hermiteℝ`. -/
theorem charpoly_adjMatrix_antifactorialTree_real (k : ℕ) (hk : 1 ≤ k) :
    ((antifactorialTree k).adjMatrix ℝ).charpoly =
      TauCeti.hermiteℝ k *
        ∏ j ∈ Finset.Ico 2 k,
          (TauCeti.hermiteℝ j) ^ ((j - 1) * (k - 1).factorial / j.factorial) := by
  rw [charpoly_adjMatrix_antifactorialTree k hk ℝ,
    ← balancedTreePoly_antifactorialBranching ℝ k hk le_rfl,
    balancedTreePoly_antifactorialBranching_real k hk le_rfl]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  rw [← balancedTreePoly_antifactorialBranching ℝ k hk (by omega),
    balancedTreePoly_antifactorialBranching_real k hk (by omega)]

end AntifactorialCharpoly

/-! ### 4. Distinct Real Eigenvalues and Concrete Witnesses -/

section AntifactorialSpectrumAndWitnesses

/-- Distinct real adjacency eigenvalue set of any finite balanced tree `(G, hG, o)` of height
`k - 1` and branching vector `antifactorialBranching k` for `2 ≤ k`: the union of
real root sets of `Polynomial.hermite j` for `2 ≤ j ≤ k`. -/
theorem range_adjEigenvalues_of_isBalancedTree_antifactorial {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {k : ℕ}
    (hk : 2 ≤ k) (hbal : hG.IsBalancedTree o (k - 1) (antifactorialBranching k)) :
    Set.range G.adjEigenvalues =
      ⋃ j ∈ Finset.Icc 2 k, {x : ℝ | Polynomial.aeval x (Polynomial.hermite j) = 0} := by
  rw [range_adjEigenvalues_of_isBalancedTree hG hbal,
    balancedTreeActiveLevels_antifactorialBranching hk]
  refine Set.iUnion₂_congr fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  ext x
  simp only [Set.mem_ofPred_eq]
  rw [balancedTreePoly_antifactorialBranching ℝ k (by omega) hj.2, ← algebraMap_int_eq,
    Polynomial.eval_map_algebraMap]

/-- Distinct real adjacency eigenvalue set of `antifactorialTree k` for `2 ≤ k`: the
union of real root sets of `Polynomial.hermite j` over `j ∈ Finset.Icc 2 k`. -/
theorem range_adjEigenvalues_antifactorialTree (k : ℕ) (hk : 2 ≤ k) :
    Set.range (antifactorialTree k).adjEigenvalues =
      ⋃ j ∈ Finset.Icc 2 k, {x : ℝ | Polynomial.aeval x (Polynomial.hermite j) = 0} :=
  range_adjEigenvalues_of_isBalancedTree_antifactorial
    (antifactorialTree_isTree k) hk (antifactorialTree_isBalancedTree k)

/-- Distinct real adjacency eigenvalue set of `antifactorialTree k` for `2 ≤ k`,
formulated with `TauCeti.hermiteℝ`. -/
theorem range_adjEigenvalues_antifactorialTree_hermiteℝ (k : ℕ) (hk : 2 ≤ k) :
    Set.range (antifactorialTree k).adjEigenvalues =
      ⋃ j ∈ Finset.Icc 2 k, {x : ℝ | (TauCeti.hermiteℝ j).eval x = 0} := by
  rw [range_adjEigenvalues_antifactorialTree k hk]
  refine Set.iUnion₂_congr fun j _ ↦ ?_
  ext x
  simp [TauCeti.eval_hermiteℝ]

/-- Distinct real adjacency eigenvalue set of the 1-vertex anti-factorial tree
`antifactorialTree 1`: `Set.range (antifactorialTree 1).adjEigenvalues = {0}`. -/
theorem range_adjEigenvalues_antifactorialTree_one :
    Set.range (antifactorialTree 1).adjEigenvalues = {0} := by
  rw [range_adjEigenvalues_of_isBalancedTree (antifactorialTree_isTree 1)
    (antifactorialTree_isBalancedTree 1), balancedTreeActiveLevels_antifactorialBranching_one]
  ext x
  simp [balancedTreePoly_one]

/-- Distinct real adjacency eigenvalue set of any 1-vertex finite balanced tree `(G, hG, o)` of
height `0` and branching vector `antifactorialBranching 1`. -/
theorem range_adjEigenvalues_of_isBalancedTree_antifactorial_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V}
    (hbal : hG.IsBalancedTree o (1 - 1) (antifactorialBranching 1)) :
    Set.range G.adjEigenvalues = {0} := by
  rw [range_adjEigenvalues_of_isBalancedTree hG hbal,
    balancedTreeActiveLevels_antifactorialBranching_one]
  ext x
  simp [balancedTreePoly_one]

/-- For `k = 4` and `j = 3` (`1 ≤ j ≤ k - 1`), the multiplicity exponent
`balancedTreeExp (4 - 1) (antifactorialBranching 4) 3` equals `(3 - 1) * 3! / 3! = 2`, which
differs from `(3 - 1) * 3! / (4 - 3)! = 12`. -/
theorem antifactorial_exp_ne_proof_typo_four_three :
    balancedTreeExp (4 - 1) (antifactorialBranching 4) 3 = 2 ∧
      (3 - 1) * (4 - 1).factorial / (4 - 3).factorial = 12 ∧
      balancedTreeExp (4 - 1) (antifactorialBranching 4) 3 ≠
        (3 - 1) * (4 - 1).factorial / (4 - 3).factorial := by
  rw [balancedTreeExp_antifactorialBranching 4 (by omega) (by omega)]
  refine ⟨by decide, by decide, by decide⟩

/-- Concrete witness: `antifactorialTree 1` has `1` vertex. -/
theorem card_antifactorialTree_one :
    Fintype.card (BalancedTreeVertex (1 - 1) (antifactorialBranching 1)) = 1 := by
  rw [card_balancedTreeVertex_antifactorialTree le_rfl]
  simp

/-- Concrete witness: over any commutative ring `R`, the adjacency characteristic polynomial of
`antifactorialTree 1` is `X`. -/
theorem charpoly_adjMatrix_antifactorialTree_one (R : Type*) [CommRing R] :
    ((antifactorialTree 1).adjMatrix R).charpoly = Polynomial.X := by
  rw [charpoly_adjMatrix_antifactorialTree 1 le_rfl R,
    show (Finset.Ico 2 1 : Finset ℕ) = ∅ by decide, Finset.prod_empty, mul_one,
    Polynomial.hermite_one, Polynomial.map_X]

private lemma hermite_two_eq : Polynomial.hermite 2 = Polynomial.X ^ 2 - 1 := by
  rw [Polynomial.hermite_add_two 0, Polynomial.hermite_one, Polynomial.hermite_zero]
  simp [pow_two]

private lemma hermite_three_eq :
    Polynomial.hermite 3 = Polynomial.X ^ 3 - 3 * Polynomial.X := by
  rw [Polynomial.hermite_add_two 1, hermite_two_eq, Polynomial.hermite_one]
  simp only [Nat.reduceAdd, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Concrete witness: `antifactorialTree 2` (`K_2`) has `2` vertices. -/
theorem card_antifactorialTree_two :
    Fintype.card (BalancedTreeVertex (2 - 1) (antifactorialBranching 2)) = 2 := by
  rw [card_balancedTreeVertex_antifactorialTree (by omega), Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num

/-- Concrete witness: over any commutative ring `R`, the adjacency characteristic polynomial of
`antifactorialTree 2` is `X ^ 2 - 1`. -/
theorem charpoly_adjMatrix_antifactorialTree_two (R : Type*) [CommRing R] :
    ((antifactorialTree 2).adjMatrix R).charpoly = Polynomial.X ^ 2 - 1 := by
  rw [charpoly_adjMatrix_antifactorialTree 2 (by omega) R,
    show (Finset.Ico 2 2 : Finset ℕ) = ∅ by decide, Finset.prod_empty, mul_one,
    hermite_two_eq, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]

/-- Concrete witness: the distinct real eigenvalues of `antifactorialTree 2` are `{-1, 1}`. -/
theorem range_adjEigenvalues_antifactorialTree_two :
    Set.range (antifactorialTree 2).adjEigenvalues = {-1, 1} := by
  rw [range_adjEigenvalues_antifactorialTree 2 (by omega),
    show (Finset.Icc 2 2 : Finset ℕ) = {2} by decide]
  ext x
  simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Set.mem_ofPred_eq,
    hermite_two_eq, map_sub, map_pow, Polynomial.aeval_X, map_one, Set.mem_insert_iff,
    Set.mem_singleton_iff, sub_eq_zero, sq_eq_one_iff, or_comm]

/-- Concrete witness: `antifactorialTree 3` (`P_5`) has `5` vertices. -/
theorem card_antifactorialTree_three :
    Fintype.card (BalancedTreeVertex (3 - 1) (antifactorialBranching 3)) = 5 := by
  rw [card_balancedTreeVertex_antifactorialTree (by omega), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

/-- Concrete witness: over any commutative ring `R`, the adjacency characteristic polynomial of
`antifactorialTree 3` is `(X ^ 3 - 3 * X) * (X ^ 2 - 1)`. -/
theorem charpoly_adjMatrix_antifactorialTree_three (R : Type*) [CommRing R] :
    ((antifactorialTree 3).adjMatrix R).charpoly =
      (Polynomial.X ^ 3 - 3 * Polynomial.X) * (Polynomial.X ^ 2 - 1) := by
  rw [charpoly_adjMatrix_antifactorialTree 3 (by omega) R,
    show (Finset.Ico 2 3 : Finset ℕ) = {2} by decide, Finset.prod_singleton,
    hermite_three_eq, hermite_two_eq]
  simp only [Nat.reduceSub, Nat.factorial_succ, Nat.factorial_zero, mul_one, one_mul,
    Nat.div_self (by norm_num : 0 < 2), pow_one, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]

/-- Concrete witness: the distinct real eigenvalues of `antifactorialTree 3` are
`{0, 1, -1, Real.sqrt 3, -Real.sqrt 3}`. -/
theorem range_adjEigenvalues_antifactorialTree_three :
    Set.range (antifactorialTree 3).adjEigenvalues =
      {0, 1, -1, Real.sqrt 3, -Real.sqrt 3} := by
  rw [range_adjEigenvalues_antifactorialTree 3 (by omega),
    show (Finset.Icc 2 3 : Finset ℕ) = {2, 3} by decide]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion, exists_prop,
    Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl | rfl, hj⟩
    · rw [hermite_two_eq, map_sub, map_pow, Polynomial.aeval_X, map_one, sub_eq_zero,
        sq_eq_one_iff] at hj
      rcases hj with rfl | rfl <;> simp
    · rw [hermite_three_eq, map_sub, map_mul, map_pow, Polynomial.aeval_X, map_ofNat] at hj
      have hfac : x * (x ^ 2 - 3) = 0 := by linear_combination hj
      rcases mul_eq_zero.mp hfac with rfl | hsq
      · simp
      · have hx2 : x ^ 2 = (Real.sqrt 3) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2 with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · refine ⟨3, Or.inr rfl, by simp⟩
    · refine ⟨2, Or.inl rfl, by simp⟩
    · refine ⟨2, Or.inl rfl, by simp⟩
    · refine ⟨3, Or.inr rfl, ?_⟩
      rw [hermite_three_eq, map_sub, map_mul, map_pow, Polynomial.aeval_X, map_ofNat,
        show (Real.sqrt 3) ^ 3 = (Real.sqrt 3) ^ 2 * Real.sqrt 3 by ring,
        Real.sq_sqrt (by norm_num)]
      ring
    · refine ⟨3, Or.inr rfl, ?_⟩
      rw [hermite_three_eq, map_sub, map_mul, map_pow, Polynomial.aeval_X, map_ofNat,
        show (-Real.sqrt 3) ^ 3 = -(Real.sqrt 3) ^ 2 * Real.sqrt 3 by ring,
        Real.sq_sqrt (by norm_num)]
      ring

/-- Negative witness: `2` is not an adjacency eigenvalue of `antifactorialTree 3`. -/
theorem notMem_range_adjEigenvalues_antifactorialTree_three :
    (2 : ℝ) ∉ Set.range (antifactorialTree 3).adjEigenvalues := by
  rw [range_adjEigenvalues_antifactorialTree_three]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro h
    have hsq := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  · intro h
    have hsq := congrArg (· ^ 2) h
    rw [neg_sq, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

end AntifactorialSpectrumAndWitnesses

end Papers.arxiv_2203_00090
