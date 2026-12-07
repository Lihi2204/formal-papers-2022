module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Damnjanović,
   "Assigned rational functions of a rooted tree", arXiv:2203.00090 (v2),
   https://arxiv.org/abs/2203.00090 (Appl. Math. Comput. Sci. 7 (2023) 1-16).
   Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.Energy
public import PaperLib.Combinatorics.SpectralGraph.BalancedTree
public import Mathlib.Analysis.Complex.Trigonometric
public import TauCeti.RingTheory.Polynomial.Dickson

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Spectral Properties and Graph Energy of Bethe Trees

Formalizes Subsection 3.2 and the Bethe tree definition from
`main.tex` (`arXiv:2203.00090v2`): the Bethe trees
$\mathcal{B}_{d, k}$ (`d ≥ 2`, `k ≥ 1`), their level cardinalities and Rojo–Soto multiplicity
exponents, realization of the balanced-tree recurrence polynomials via Dickson polynomials of the
second kind `Polynomial.dickson 2 (d - 1) j`, the characteristic polynomial factorization, the
distinct real eigenvalue characterization, the closed-form sum of absolute values of roots of
Dickson polynomials of the second kind, and the closed-form graph energy formulas.

## Main declarations

- **Definition and tree structure**: `betheBranching`, `betheBranching_def`,
  `betheBranching_apply`, `coe_betheBranching`, `betheTree`, `betheTree_def`,
  `betheTree_adj_iff`, `instDecidableRelBetheTreeAdj`, `betheTree_isTree`,
  `betheTree_isBalancedTree`.
- **Level cardinalities, multiplicity exponents, and active levels**:
  `levelCard_betheBranching`, `card_balancedTreeVertex_betheTree`,
  `balancedTreeExp_betheBranching`, `balancedTreeExp_betheBranching_two`,
  `balancedTreeActiveLevels_betheBranching_of_three_le`,
  `balancedTreeActiveLevels_betheBranching_two`.
- **Dickson recurrence realization & characteristic polynomial**:
  `balancedTreePoly_betheBranching`, `charpoly_adjMatrix_of_isBalancedTree_bethe`,
  `charpoly_adjMatrix_betheTree`, `charpoly_adjMatrix_betheTree_two`.
- **Dickson roots & distinct real spectrum**:
  `eval_dickson_two_eq_zero_iff`, `roots_dickson_two_real`,
  `range_adjEigenvalues_of_isBalancedTree_bethe_of_three_le`,
  `range_adjEigenvalues_of_isBalancedTree_bethe_two`,
  `range_adjEigenvalues_betheTree_of_three_le`, `range_adjEigenvalues_betheTree_two`.
- **Sum of absolute values of Dickson roots & graph energy**:
  `dicksonAbsRootSum`, `dicksonAbsRootSum_def`, `dicksonAbsRootSum_eq_sum_cos`,
  `dicksonAbsRootSum_zero`, `dicksonAbsRootSum_one`, `dicksonAbsRootSum_eq_sum_real_roots`,
  `dicksonAbsRootSum_eq_sum_roots`, `dicksonAbsRootSum_of_odd_abs`,
  `dicksonAbsRootSum_of_even_abs`, `dicksonAbsRootSum_of_odd`, `dicksonAbsRootSum_of_even`,
  `dicksonAbsRootSum_neg_one_two`, `not_exists_sq_eq_neg_one_dicksonAbsRootSum_formula`,
  `betheEnergyCoeff`, `betheEnergyCoeff_def`, `betheEnergyCoeff_of_odd`,
  `betheEnergyCoeff_of_even`, `dicksonAbsRootSum_succ_sub`,
  `energy_betheTree_eq_sum_dicksonAbsRootSum`,
  `energy_of_isBalancedTree_bethe_of_three_le`, `energy_of_isBalancedTree_bethe_two`,
  `energy_betheTree_of_three_le`, `energy_betheTree_two`, and concrete low-order witnesses.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.00090v2`):
- Section 1 (lines 79–83), definition of $\mathcal{B}_{d, k}$: `betheBranching`, `betheTree`,
  `betheTree_isTree`, `betheTree_isBalancedTree`.
- Subsection 3.2 (, lines 704–718), Dickson recurrence Eq.
  `\eqref{dickson_realization}`: `balancedTreePoly_betheBranching`.
- Theorem  / Eq. `\eqref{bethe_p}` (lines 720–732):
  `levelCard_betheBranching`, `balancedTreeExp_betheBranching`,
  `charpoly_adjMatrix_of_isBalancedTree_bethe`, `charpoly_adjMatrix_betheTree`,
  `charpoly_adjMatrix_betheTree_two`.
- Corollary (lines 736–750) / Eqs. `\eqref{sigma_bethe_3}`–`\eqref{sigma_bethe_2}`:
  `eval_dickson_two_eq_zero_iff`, `range_adjEigenvalues_of_isBalancedTree_bethe_of_three_le`,
  `range_adjEigenvalues_of_isBalancedTree_bethe_two`,
  `range_adjEigenvalues_betheTree_of_three_le`, `range_adjEigenvalues_betheTree_two`.
- Lemma  (lines 777–836): `dicksonAbsRootSum`,
  `dicksonAbsRootSum_eq_sum_cos`, `dicksonAbsRootSum_eq_sum_real_roots`,
  `dicksonAbsRootSum_of_odd_abs`, `dicksonAbsRootSum_of_even_abs`,
  `dicksonAbsRootSum_of_odd`, `dicksonAbsRootSum_of_even`.
- Theorem  / Eqs. `\eqref{bethe_energy_1}`–`\eqref{bethe_energy_2}`
  (lines 754–773, 842–887): `betheEnergyCoeff`, `dicksonAbsRootSum_succ_sub`,
  `energy_of_isBalancedTree_bethe_of_three_le`, `energy_of_isBalancedTree_bethe_two`,
  `energy_betheTree_of_three_le`, `energy_betheTree_two`.

## Formalization Notes

In `main.tex`, Subsection 3.2 (line 714) introduces $E_j(x, a)$
for an arbitrary fixed constant $a \in \mathbb{R}$, and Lemma  (lines 777–789)
states $\Psi(E_j(x, a)) = 2\sqrt{a}(\cot(\pi/(2j+2)) - 1)$ for odd $j$ and
$2\sqrt{a}(\csc(\pi/(2j+2)) - 1)$ for even $j$ by rewriting
$\sum_{h=1}^j |2\sqrt{a}\cos(h\pi/(j+1))| = 2\sqrt{a}\sum_{h=1}^j |\cos(h\pi/(j+1))|$. This step
requires $a \ge 0$ (which holds in the Bethe tree application $a = d - 1 \ge 1$): for $a < 0$,
the complex roots of $E_j(x, a)$ are purely imaginary with modulus $2\sqrt{|a|}|\cos(h\pi/(j+1))|$,
so $\Psi(E_j(x, a))$ carries the factor $2\sqrt{|a|}$ rather than $2\sqrt{a}$
(`dicksonAbsRootSum_of_odd_abs`, `dicksonAbsRootSum_of_even_abs`, `dicksonAbsRootSum_neg_one_two`,
`not_exists_sq_eq_neg_one_dicksonAbsRootSum_formula`).
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2203_00090

open SimpleGraph

/-! ### 1. Definition and Tree Structure of Bethe Trees -/

section BetheTreeDef

/-- Branching vector of the Bethe tree $\mathcal{B}_{d, k}$ (`2 ≤ d`) of height `k - 1`
(for `1 ≤ k`), assigning `d - 1` children to every vertex at 0-indexed depth `j < k - 1`. -/
def betheBranching (d k : ℕ) (hd : 2 ≤ d) : Fin (k - 1) → ℕ+ :=
  fun _ ↦ ⟨d - 1, by omega⟩

/-- Definitional expansion of `betheBranching`. -/
theorem betheBranching_def (d k : ℕ) (hd : 2 ≤ d) :
    betheBranching d k hd = fun _ ↦ ⟨d - 1, by omega⟩ := by rfl

/-- Evaluation of `betheBranching` at a level index `j : Fin (k - 1)`. -/
@[simp, grind =]
theorem betheBranching_apply (d k : ℕ) (hd : 2 ≤ d) (j : Fin (k - 1)) :
    betheBranching d k hd j = ⟨d - 1, by omega⟩ := by rfl

/-- Integer-valued coercion of `betheBranching d k hd j`. -/
theorem coe_betheBranching (d k : ℕ) (hd : 2 ≤ d) (j : Fin (k - 1)) :
    (betheBranching d k hd j : ℕ) = d - 1 := by rfl

/-- The canonical Bethe tree $\mathcal{B}_{d, k}$ (`2 ≤ d`, having `k` levels and height `k - 1`
for `1 ≤ k`), defined as the balanced tree with branching vector `betheBranching d k hd`. -/
def betheTree (d k : ℕ) (hd : 2 ≤ d) :
    SimpleGraph (BalancedTreeVertex (k - 1) (betheBranching d k hd)) :=
  balancedTree (k - 1) (betheBranching d k hd)

/-- Definitional expansion of `betheTree`. -/
theorem betheTree_def (d k : ℕ) (hd : 2 ≤ d) :
    betheTree d k hd = balancedTree (k - 1) (betheBranching d k hd) := by rfl

/-- Decidable adjacency instance for `betheTree`. -/
instance instDecidableRelBetheTreeAdj (d k : ℕ) (hd : 2 ≤ d) :
    DecidableRel (betheTree d k hd).Adj :=
  inferInstanceAs (DecidableRel (balancedTree (k - 1) (betheBranching d k hd)).Adj)

/-- Adjacency characterization in `betheTree d k hd`: two vertices are adjacent iff their levels
differ by `1` and dividing the deeper vertex's index by `d - 1` recovers the shallower vertex's
index. -/
@[simp, grind =]
theorem betheTree_adj_iff {d k : ℕ} (hd : 2 ≤ d)
    {u v : BalancedTreeVertex (k - 1) (betheBranching d k hd)} :
    (betheTree d k hd).Adj u v ↔
      (∃ _ : v.level.val = u.level.val + 1, v.idx.val / (d - 1) = u.idx.val) ∨
      (∃ _ : u.level.val = v.level.val + 1, u.idx.val / (d - 1) = v.idx.val) := by
  rw [betheTree_def, balancedTree_adj_iff]
  simp only [betheBranching_apply, PNat.mk_coe]

/-- Every canonical Bethe tree `betheTree d k hd` is a tree. -/
theorem betheTree_isTree (d k : ℕ) (hd : 2 ≤ d) : (betheTree d k hd).IsTree :=
  balancedTree_isTree (k - 1) (betheBranching d k hd)

/-- Every canonical Bethe tree `betheTree d k hd` rooted at `SimpleGraph.balancedTreeRoot` is a
balanced tree of height `k - 1` with branching vector `betheBranching d k hd`. -/
theorem betheTree_isBalancedTree (d k : ℕ) (hd : 2 ≤ d) :
    (betheTree_isTree d k hd).IsBalancedTree
      (balancedTreeRoot (k - 1) (betheBranching d k hd)) (k - 1) (betheBranching d k hd) :=
  IsTree.isBalancedTree_balancedTree (k - 1) (betheBranching d k hd)

end BetheTreeDef

/-! ### 2. Level Cardinalities, Multiplicity Exponents, and Active Levels -/

section BetheTreeCounting

/-- Exact level cardinality formula for `betheBranching d k hd`: at depth `m ≤ k - 1`, there are
`(d - 1) ^ m` vertices. -/
theorem levelCard_betheBranching {d k : ℕ} (hd : 2 ≤ d) {m : ℕ} (hm : m ≤ k - 1) :
    levelCard (k - 1) (betheBranching d k hd) m = (d - 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [levelCard_succ_of_lt (Nat.lt_of_succ_le hm), betheBranching_apply, PNat.mk_coe,
      ih (Nat.le_of_succ_le hm), pow_succ]

/-- Total vertex count of `betheTree d k hd` for `1 ≤ k`, expressed as the geometric sum
`∑ m ∈ Finset.range k, (d - 1) ^ m`. -/
theorem card_balancedTreeVertex_betheTree {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    Fintype.card (BalancedTreeVertex (k - 1) (betheBranching d k hd)) =
      ∑ m ∈ Finset.range k, (d - 1) ^ m := by
  rw [card_balancedTreeVertex_eq_sum_range, show k - 1 + 1 = k by omega]
  exact Finset.sum_congr rfl fun m hm ↦
    levelCard_betheBranching hd (by rw [Finset.mem_range] at hm; omega)

/-- Closed formula for the Rojo–Soto multiplicity exponent of `betheBranching d k hd` on
`1 ≤ j ≤ k - 1`: `balancedTreeExp (k - 1) (betheBranching d k hd) j` equals
`(d - 2) * (d - 1) ^ (k - 1 - j)`. -/
theorem balancedTreeExp_betheBranching {d k : ℕ} (hd : 2 ≤ d) {j : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) :
    balancedTreeExp (k - 1) (betheBranching d k hd) j = (d - 2) * (d - 1) ^ (k - 1 - j) := by
  rw [balancedTreeExp_eq_mul hj1 hjk, levelCard_betheBranching hd (Nat.sub_le (k - 1) j),
    betheBranching_apply, PNat.mk_coe, show d - 1 - 1 = d - 2 by omega, mul_comm]

/-- For `d = 2` (the path-tree case $\mathcal{B}_{2, k}$), every lower Rojo–Soto multiplicity
exponent on `1 ≤ j ≤ k - 1` vanishes. -/
@[simp]
theorem balancedTreeExp_betheBranching_two {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) :
    balancedTreeExp (k - 1) (betheBranching 2 k le_rfl) j = 0 := by
  rw [balancedTreeExp_betheBranching le_rfl hj1 hjk]
  simp

/-- For `3 ≤ d` and `1 ≤ k`, the active polynomial levels of `betheBranching d k` are precisely
`Finset.Icc 1 k`. -/
theorem balancedTreeActiveLevels_betheBranching_of_three_le {d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k) :
    balancedTreeActiveLevels (k - 1) (betheBranching d k (by omega)) = Finset.Icc 1 k := by
  ext j
  rw [Finset.mem_Icc]
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simp
  · rcases lt_or_ge j k with hjk | hkj
    · rw [mem_balancedTreeActiveLevels_iff_ne_one hj1 (by omega), betheBranching_apply, PNat.mk_coe]
      omega
    · rcases eq_or_lt_of_le hkj with rfl | hgt
      · have hmem := succ_mem_balancedTreeActiveLevels (k - 1) (betheBranching d k (by omega))
        rw [show (k - 1) + 1 = k by omega] at hmem
        exact ⟨fun _ ↦ ⟨hk, le_rfl⟩, fun _ ↦ hmem⟩
      · simp only [mem_balancedTreeActiveLevels_iff]
        constructor <;> intro h <;> omega

/-- For `d = 2` and `1 ≤ k`, the sole active polynomial level of `betheBranching 2 k le_rfl` is
`{k}`. -/
theorem balancedTreeActiveLevels_betheBranching_two {k : ℕ} (hk : 1 ≤ k) :
    balancedTreeActiveLevels (k - 1) (betheBranching 2 k le_rfl) = {k} := by
  ext j
  rw [Finset.mem_singleton]
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simp; omega
  · rcases lt_or_ge j k with hjk | hkj
    · rw [mem_balancedTreeActiveLevels_iff_ne_one hj1 (by omega), betheBranching_apply, PNat.mk_coe]
      omega
    · rcases eq_or_lt_of_le hkj with rfl | hgt
      · have hmem := succ_mem_balancedTreeActiveLevels (k - 1) (betheBranching 2 k le_rfl)
        rw [show (k - 1) + 1 = k by omega] at hmem
        exact ⟨fun _ ↦ rfl, fun _ ↦ hmem⟩
      · simp only [mem_balancedTreeActiveLevels_iff]
        constructor <;> intro h <;> omega

end BetheTreeCounting

/-! ### 3. Dickson Recurrence Realization and Characteristic Polynomial -/

section BetheTreeCharpoly

/-- Realization of the balanced-tree recurrence polynomials of a Bethe tree (`2 ≤ d`) via
Dickson polynomials of the second kind `Polynomial.dickson 2 ((d - 1 : ℕ) : R) j` for `j ≤ k`. -/
theorem balancedTreePoly_betheBranching (R : Type*) [CommRing R] (d k : ℕ) (hd : 2 ≤ d) {j : ℕ}
    (hjk : j ≤ k) :
    balancedTreePoly R (k - 1) (betheBranching d k hd) j =
      Polynomial.dickson 2 ((d - 1 : ℕ) : R) j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 =>
      rw [balancedTreePoly_zero, Polynomial.dickson_zero]
      norm_num
    | 1 => rw [balancedTreePoly_one, Polynomial.dickson_one]
    | n + 2 =>
      rw [balancedTreePoly_add_two R (k - 1) (betheBranching d k hd) (by omega),
        betheBranching_apply, PNat.mk_coe, ih (n + 1) (by omega) (by omega),
        ih n (by omega) (by omega), Polynomial.dickson_add_two]

/-- Characteristic polynomial factorization in terms of `Polynomial.dickson 2 ((d - 1 : ℕ) : R)`
for any finite balanced tree `(G, hG, o)` of height `k - 1` (`1 ≤ k`) and branching vector
`betheBranching d k hd` over any commutative ring `R`. -/
theorem charpoly_adjMatrix_of_isBalancedTree_bethe {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {d k : ℕ} (hd : 2 ≤ d)
    (hk : 1 ≤ k) (hbal : hG.IsBalancedTree o (k - 1) (betheBranching d k hd))
    (R : Type*) [CommRing R] :
    (G.adjMatrix R).charpoly =
      Polynomial.dickson 2 ((d - 1 : ℕ) : R) k *
        ∏ j ∈ Finset.Ico 1 k,
          (Polynomial.dickson 2 ((d - 1 : ℕ) : R) j) ^ ((d - 2) * (d - 1) ^ (k - 1 - j)) := by
  rw [charpoly_adjMatrix_of_isBalancedTree hG hbal R,
    Finset.prod_Icc_succ_top (by omega : 1 ≤ k - 1 + 1),
    balancedTreeExp_succ_self, pow_one, mul_comm, show k - 1 + 1 = k by omega,
    balancedTreePoly_betheBranching R d k hd le_rfl]
  congr 1
  rw [← Finset.Ico_add_one_right_eq_Icc, show k - 1 + 1 = k by omega]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  rw [balancedTreePoly_betheBranching R d k hd (by omega),
    balancedTreeExp_betheBranching hd (by omega) (by omega)]

/-- Characteristic polynomial factorization for the canonical Bethe tree `betheTree d k hd`
(`2 ≤ d`, `1 ≤ k`) over any commutative ring `R`, expressed in terms of Dickson polynomials of
the second kind `Polynomial.dickson 2 ((d - 1 : ℕ) : R)`. -/
theorem charpoly_adjMatrix_betheTree (d k : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k)
    (R : Type*) [CommRing R] :
    ((betheTree d k hd).adjMatrix R).charpoly =
      Polynomial.dickson 2 ((d - 1 : ℕ) : R) k *
        ∏ j ∈ Finset.Ico 1 k,
          (Polynomial.dickson 2 ((d - 1 : ℕ) : R) j) ^ ((d - 2) * (d - 1) ^ (k - 1 - j)) :=
  charpoly_adjMatrix_of_isBalancedTree_bethe
    (betheTree_isTree d k hd) hd hk (betheTree_isBalancedTree d k hd) R

/-- For `d = 2` and `1 ≤ k`, the adjacency characteristic polynomial of `betheTree 2 k le_rfl` over
any commutative ring `R` equals `Polynomial.dickson 2 (1 : R) k`. -/
theorem charpoly_adjMatrix_betheTree_two (k : ℕ) (hk : 1 ≤ k) (R : Type*) [CommRing R] :
    ((betheTree 2 k le_rfl).adjMatrix R).charpoly = Polynomial.dickson 2 (1 : R) k := by
  rw [charpoly_adjMatrix_betheTree 2 k le_rfl hk R]
  simp

end BetheTreeCharpoly

/-! ### 4. Real Roots of Dickson Polynomials and Distinct Spectrum of Bethe Trees -/

section BetheTreeSpectrum

private lemma natDegree_dickson_two {R : Type*} [CommRing R] [Nontrivial R] (c : R) (j : ℕ) :
    (Polynomial.dickson 2 c j).natDegree = j := by
  induction j using Nat.twoStepInduction with
  | zero =>
    rw [Polynomial.dickson_zero]
    norm_num
  | one =>
    rw [Polynomial.dickson_one, Polynomial.natDegree_X]
  | more n ih0 ih1 =>
    have hne1 : Polynomial.dickson 2 c (n + 1) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at ih1
      omega
    rw [Polynomial.dickson_add_two, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_X_mul hne1, ih1]
    · rw [Polynomial.natDegree_X_mul hne1, ih1]
      have := (Polynomial.natDegree_C_mul_le c (Polynomial.dickson 2 c n)).trans ih0.le
      omega

private lemma dickson_two_ne_zero {R : Type*} [CommRing R] [Nontrivial R] (c : R) (j : ℕ) :
    Polynomial.dickson 2 c j ≠ 0 := by
  cases j with
  | zero =>
    rw [Polynomial.dickson_zero]
    norm_num
  | succ n =>
    intro h0
    have hd := natDegree_dickson_two c (n + 1)
    rw [h0, Polynomial.natDegree_zero] at hd
    omega

/-- Trigonometric root characterization of real Dickson polynomials of the second kind
`Polynomial.dickson 2 a j` for `0 < a`. -/
theorem eval_dickson_two_eq_zero_iff {a : ℝ} (ha : 0 < a) (j : ℕ) (x : ℝ) :
    (Polynomial.dickson 2 a j).eval x = 0 ↔
      ∃ h ∈ Finset.Icc 1 j, x = 2 * Real.sqrt a * Real.cos ((h : ℝ) / (j + 1) * Real.pi) := by
  set s : ℝ := Real.sqrt a
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ha
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = a := Real.sq_sqrt ha.le
  have hscale :
      ∀ y : ℝ, (Polynomial.dickson 2 a j).eval y =
        s ^ j * (Polynomial.Chebyshev.U ℝ j).eval (y / (2 * s)) := by
    intro y
    have hy : y = s * (y / s) := (mul_div_cancel₀ y hs_ne).symm
    conv_lhs => rw [hy, ← hs_sq, Polynomial.dickson_two_sq_eval_mul]
    congr 1
    have h2 : y / s = 2 * (y / (2 * s)) := by field_simp [hs_ne]
    rw [h2, ← Polynomial.Chebyshev.S_comp_two_mul_X, Polynomial.eval_comp]
    simp
  have hU_ne : Polynomial.Chebyshev.U ℝ j ≠ 0 := by
    intro h0
    refine dickson_two_ne_zero a j (Polynomial.funext fun y ↦ ?_)
    rw [hscale y, h0, Polynomial.eval_zero, mul_zero]
    simp
  rw [hscale x, mul_eq_zero, pow_eq_zero_iff']
  simp only [hs_ne, false_and, false_or, ← Polynomial.IsRoot.def, ← Polynomial.mem_roots hU_ne,
    Polynomial.Chebyshev.roots_U_real j, Finset.mem_val, Finset.mem_image]
  constructor
  · rintro ⟨r, hr, hr_eq⟩
    rw [Finset.mem_range] at hr
    refine ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    have hcos : Real.cos (((r + 1 : ℕ) : ℝ) / ((j : ℝ) + 1) * Real.pi) = x / (2 * s) := by
      convert hr_eq using 2
      push_cast
      ring
    rw [hcos, mul_div_cancel₀ x (by positivity)]
  · rintro ⟨h, hh, rfl⟩
    rw [Finset.mem_Icc] at hh
    refine ⟨h - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [mul_div_cancel_left₀ _ (by positivity)]
    congr 1
    have hh1 : ((h - 1 : ℕ) : ℝ) + 1 = (h : ℝ) := by exact_mod_cast Nat.sub_add_cancel hh.1
    rw [hh1]
    ring

/-- Distinct real adjacency eigenvalue set of `betheTree d k hd` for `3 ≤ d` and `1 ≤ k`. -/
theorem range_adjEigenvalues_betheTree_of_three_le {d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k) :
    Set.range (betheTree d k (by omega)).adjEigenvalues =
      {x : ℝ | ∃ j ∈ Finset.Icc 1 k, ∃ h ∈ Finset.Icc 1 j,
        x = 2 * Real.sqrt (d - 1) * Real.cos ((h : ℝ) / (j + 1) * Real.pi)} := by
  rw [range_adjEigenvalues_of_isBalancedTree (betheTree_isTree d k (by omega))
    (betheTree_isBalancedTree d k (by omega)),
    balancedTreeActiveLevels_betheBranching_of_three_le hd hk]
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  have ha : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hcast : (((d - 1 : ℕ) : ℝ)) = (d : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
  constructor
  · rintro ⟨j, hj, hroot⟩
    rw [balancedTreePoly_betheBranching ℝ d k (by omega) (Finset.mem_Icc.mp hj).2, hcast] at hroot
    obtain ⟨h, hh, hx⟩ := (eval_dickson_two_eq_zero_iff ha j x).mp hroot
    exact ⟨j, hj, h, hh, hx⟩
  · rintro ⟨j, hj, h, hh, hx⟩
    refine ⟨j, hj, ?_⟩
    rw [balancedTreePoly_betheBranching ℝ d k (by omega) (Finset.mem_Icc.mp hj).2, hcast]
    exact (eval_dickson_two_eq_zero_iff ha j x).mpr ⟨h, hh, hx⟩

/-- Distinct real adjacency eigenvalue set of `betheTree 2 k le_rfl` for `1 ≤ k`. -/
theorem range_adjEigenvalues_betheTree_two {k : ℕ} (hk : 1 ≤ k) :
    Set.range (betheTree 2 k le_rfl).adjEigenvalues =
      {x : ℝ | ∃ h ∈ Finset.Icc 1 k, x = 2 * Real.cos ((h : ℝ) / (k + 1) * Real.pi)} := by
  rw [range_adjEigenvalues_of_isBalancedTree (betheTree_isTree 2 k le_rfl)
    (betheTree_isBalancedTree 2 k le_rfl),
    balancedTreeActiveLevels_betheBranching_two hk]
  ext x
  simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Set.mem_ofPred_eq]
  rw [balancedTreePoly_betheBranching ℝ 2 k le_rfl le_rfl]
  norm_num [eval_dickson_two_eq_zero_iff (zero_lt_one' ℝ) k x]

/-- Distinct real adjacency eigenvalue set of any finite balanced tree `(G, hG, o)` of height
`k - 1` (`1 ≤ k`) and branching vector `betheBranching d k hd` for `3 ≤ d`. -/
theorem range_adjEigenvalues_of_isBalancedTree_bethe_of_three_le {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V}
    {d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k)
    (hbal : hG.IsBalancedTree o (k - 1) (betheBranching d k (by omega))) :
    Set.range G.adjEigenvalues =
      {x : ℝ | ∃ j ∈ Finset.Icc 1 k, ∃ h ∈ Finset.Icc 1 j,
        x = 2 * Real.sqrt (d - 1) * Real.cos ((h : ℝ) / (j + 1) * Real.pi)} := by
  obtain ⟨e⟩ := hbal.nonempty_iso_balancedTree
  have heq : Set.range G.adjEigenvalues =
      Set.range (balancedTree (k - 1) (betheBranching d k (by omega))).adjEigenvalues := by
    rw [e.adjEigenvalues_eq, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  simpa only [betheTree_def] using heq.trans (range_adjEigenvalues_betheTree_of_three_le hd hk)

/-- Distinct real adjacency eigenvalue set of any finite balanced tree `(G, hG, o)` of height
`k - 1` (`1 ≤ k`) and branching vector `betheBranching 2 k le_rfl`. -/
theorem range_adjEigenvalues_of_isBalancedTree_bethe_two {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V}
    {k : ℕ} (hk : 1 ≤ k)
    (hbal : hG.IsBalancedTree o (k - 1) (betheBranching 2 k le_rfl)) :
    Set.range G.adjEigenvalues =
      {x : ℝ | ∃ h ∈ Finset.Icc 1 k, x = 2 * Real.cos ((h : ℝ) / (k + 1) * Real.pi)} := by
  obtain ⟨e⟩ := hbal.nonempty_iso_balancedTree
  have heq : Set.range G.adjEigenvalues =
      Set.range (balancedTree (k - 1) (betheBranching 2 k le_rfl)).adjEigenvalues := by
    rw [e.adjEigenvalues_eq, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  simpa only [betheTree_def] using heq.trans (range_adjEigenvalues_betheTree_two hk)

end BetheTreeSpectrum

/-! ### 5. Sum of Absolute Values of Dickson Roots (Lemma 4) -/

section BetheTreeDicksonAbsRootSum

/-- Sum $\Psi(E_j(x, a))$ of absolute values of all complex roots (counted with multiplicity) of
the `j`-th Dickson polynomial of the second kind `Polynomial.dickson 2 (a : ℂ) j`. -/
noncomputable def dicksonAbsRootSum (a : ℝ) (j : ℕ) : ℝ :=
  (((Polynomial.dickson 2 (a : ℂ) j).roots).map norm).sum

/-- Definitional expansion of `dicksonAbsRootSum`. -/
theorem dicksonAbsRootSum_def (a : ℝ) (j : ℕ) :
    dicksonAbsRootSum a j = (((Polynomial.dickson 2 (a : ℂ) j).roots).map norm).sum := by rfl

private lemma dickson_two_zero_of_one_le {R : Type*} [CommRing R] (j : ℕ) (hj : 1 ≤ j) :
    Polynomial.dickson 2 (0 : R) j = Polynomial.X ^ j := by
  induction j using Nat.twoStepInduction with
  | zero => omega
  | one => rw [Polynomial.dickson_one, pow_one]
  | more n _ ih1 =>
    rw [Polynomial.dickson_add_two, ih1 (by omega), Polynomial.C_0, zero_mul, sub_zero,
      ← pow_succ']

private lemma map_dickson_two {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : R)
    (j : ℕ) :
    (Polynomial.dickson 2 c j).map φ = Polynomial.dickson 2 (φ c) j := by
  induction j using Nat.twoStepInduction with
  | zero =>
    rw [Polynomial.dickson_zero, Polynomial.dickson_zero]
    norm_num
  | one => rw [Polynomial.dickson_one, Polynomial.dickson_one, Polynomial.map_X]
  | more n ih0 ih1 =>
    rw [Polynomial.dickson_add_two, Polynomial.dickson_add_two, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, ih1, ih0]

private lemma dicksonRoot_strictAntiOn (a : ℝ) (ha : 0 < a) (j : ℕ) :
    StrictAntiOn
      (fun h : ℕ ↦ 2 * Real.sqrt a * Real.cos ((h : ℝ) / (j + 1) * Real.pi))
      (Finset.Icc 1 j : Set ℕ) := by
  intro h₁ hh₁ h₂ hh₂ hlt
  simp only [Finset.coe_Icc, Set.mem_Icc] at hh₁ hh₂
  have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hmem : ∀ h : ℕ, h ≤ j → (h : ℝ) / ((j : ℝ) + 1) * Real.pi ∈ Set.Icc 0 Real.pi := by
    intro h hh
    have hnonneg : (0 : ℝ) ≤ (h : ℝ) / ((j : ℝ) + 1) * Real.pi :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg h) hj_pos.le) Real.pi_pos.le
    refine ⟨hnonneg, ?_⟩
    have hle : (h : ℝ) ≤ (j : ℝ) + 1 := by
      have : (h : ℝ) ≤ j := by exact_mod_cast hh
      linarith
    have hdiv : (h : ℝ) / ((j : ℝ) + 1) ≤ 1 := (div_le_one hj_pos).mpr hle
    nlinarith [Real.pi_pos]
  refine mul_lt_mul_of_pos_left
    (Real.strictAntiOn_cos (hmem h₁ hh₁.2) (hmem h₂ hh₂.2) (by gcongr)) (by positivity)

/-- Trigonometric sum representation of `dicksonAbsRootSum a j` valid for all `a : ℝ` and `j : ℕ`,
replacing `a` by `|a|` so the formula holds uniformly for `a < 0`, `a = 0`, and `a > 0`. -/
theorem dicksonAbsRootSum_eq_sum_cos (a : ℝ) (j : ℕ) :
    dicksonAbsRootSum a j =
      ∑ h ∈ Finset.Icc 1 j, |2 * Real.sqrt |a| * Real.cos ((h : ℝ) / (j + 1) * Real.pi)| := by
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · set b : ℝ := -a
    have hb : 0 < b := neg_pos.mpr ha_neg
    have hb_abs : |a| = b := abs_of_neg ha_neg
    let s : ℂ := Complex.I * (Real.sqrt b : ℂ)
    have hs_sq : s ^ 2 = (a : ℂ) := by
      calc
        s ^ 2 = Complex.I ^ 2 * ((Real.sqrt b : ℝ) : ℂ) ^ 2 := by dsimp only [s]; ring
        _ = (-1) * (((Real.sqrt b) ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq, Complex.ofReal_pow]
        _ = (-1) * (b : ℂ) := by rw [Real.sq_sqrt hb.le]
        _ = (a : ℂ) := by dsimp only [b]; push_cast; ring
    let f : ℕ → ℂ := fun h ↦
      Complex.I * ((2 * Real.sqrt b * Real.cos ((h : ℝ) / (j + 1) * Real.pi) : ℝ) : ℂ)
    have hinj : Set.InjOn f (Finset.Icc 1 j : Set ℕ) :=
      (mul_right_injective₀ Complex.I_ne_zero).comp_injOn
        (Complex.ofReal_injective.comp_injOn (dicksonRoot_strictAntiOn b hb j).injOn)
    have hroots_finset :
        (Polynomial.dickson 2 (a : ℂ) j).roots = ((Finset.Icc 1 j).image f).val := by
      refine Polynomial.roots_eq_of_degree_eq_card (fun z hz ↦ ?_) ?_
      · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hz
        have hfh : f h = s * ((2 * Real.cos ((h : ℝ) / (j + 1) * Real.pi) : ℝ) : ℂ) := by
          dsimp only [f, s]
          push_cast
          ring
        have hcheb_real :
            (Polynomial.Chebyshev.S ℝ (j : ℤ)).eval
              (2 * Real.cos ((h : ℝ) / (j + 1) * Real.pi)) = 0 := by
          have h1 := (eval_dickson_two_eq_zero_iff zero_lt_one j
            (2 * Real.cos ((h : ℝ) / (j + 1) * Real.pi))).mpr ⟨h, hh, by simp⟩
          have h2 := Polynomial.dickson_two_sq_eval_mul (1 : ℝ)
            (2 * Real.cos ((h : ℝ) / (j + 1) * Real.pi)) j
          norm_num at h2
          linarith
        have hcheb_cplx :
            (Polynomial.Chebyshev.S ℂ (j : ℤ)).eval
              ((2 * Real.cos ((h : ℝ) / (j + 1) * Real.pi) : ℝ) : ℂ) = 0 := by
          rw [← Polynomial.Chebyshev.map_S Complex.ofRealHom (j : ℤ), Polynomial.eval_map,
            ← Complex.ofRealHom_eq_coe, Polynomial.eval₂_hom, hcheb_real, map_zero]
        rw [hfh, ← hs_sq, Polynomial.dickson_two_sq_eval_mul, hcheb_cplx, mul_zero]
      · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel,
          Polynomial.degree_eq_natDegree (dickson_two_ne_zero (a : ℂ) j),
          natDegree_dickson_two]
    rw [dicksonAbsRootSum_def, hroots_finset, Finset.image_val_of_injOn hinj, Multiset.map_map,
      Function.comp_def, Finset.sum_eq_multiset_sum]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun h _ ↦ ?_)
    dsimp only [f]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hb_abs]
  · rw [abs_zero, Real.sqrt_zero]
    simp only [mul_zero, zero_mul, abs_zero, Finset.sum_const_zero]
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [dicksonAbsRootSum_def, Polynomial.dickson_zero]
      norm_num
    · rw [dicksonAbsRootSum_def, Complex.ofReal_zero, dickson_two_zero_of_one_le j hj1,
        Polynomial.roots_X_pow, Multiset.map_nsmul, Multiset.map_singleton, norm_zero,
        Multiset.sum_nsmul, Multiset.sum_singleton, nsmul_zero]
  · let f : ℕ → ℂ := fun h ↦
      ((2 * Real.sqrt a * Real.cos ((h : ℝ) / (j + 1) * Real.pi) : ℝ) : ℂ)
    have hinj : Set.InjOn f (Finset.Icc 1 j : Set ℕ) :=
      Complex.ofReal_injective.comp_injOn (dicksonRoot_strictAntiOn a ha_pos j).injOn
    have hroots_finset :
        (Polynomial.dickson 2 (a : ℂ) j).roots = ((Finset.Icc 1 j).image f).val := by
      refine Polynomial.roots_eq_of_degree_eq_card (fun z hz ↦ ?_) ?_
      · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hz
        have hreal : (Polynomial.dickson 2 a j).eval
            (2 * Real.sqrt a * Real.cos ((h : ℝ) / (j + 1) * Real.pi)) = 0 :=
          (eval_dickson_two_eq_zero_iff ha_pos j _).mpr ⟨h, hh, rfl⟩
        have hmap : Polynomial.dickson 2 (a : ℂ) j =
            (Polynomial.dickson 2 a j).map Complex.ofRealHom := by
          rw [map_dickson_two Complex.ofRealHom a j, Complex.ofRealHom_eq_coe]
        dsimp only [f]
        rw [hmap, Polynomial.eval_map, ← Complex.ofRealHom_eq_coe, Polynomial.eval₂_hom, hreal,
          map_zero]
      · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel,
          Polynomial.degree_eq_natDegree (dickson_two_ne_zero (a : ℂ) j),
          natDegree_dickson_two]
    rw [dicksonAbsRootSum_def, hroots_finset, Finset.image_val_of_injOn hinj, Multiset.map_map,
      Function.comp_def, Finset.sum_eq_multiset_sum, abs_of_pos ha_pos]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun h _ ↦ ?_)
    dsimp only [f]
    rw [Complex.norm_real, Real.norm_eq_abs]

/-- At `j = 0`, `dicksonAbsRootSum a 0` vanishes. -/
@[simp]
theorem dicksonAbsRootSum_zero (a : ℝ) : dicksonAbsRootSum a 0 = 0 := by
  simp [dicksonAbsRootSum_eq_sum_cos]

/-- At `j = 1`, `dicksonAbsRootSum a 1` vanishes because `E_1(x, a) = x` has sole root `0`. -/
@[simp]
theorem dicksonAbsRootSum_one (a : ℝ) : dicksonAbsRootSum a 1 = 0 := by
  simp only [dicksonAbsRootSum_eq_sum_cos, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
  rw [show (1 : ℝ) / (1 + 1) * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two]
  simp

/-- Multiset of real roots of `Polynomial.dickson 2 a j` for `0 < a`. -/
theorem roots_dickson_two_real {a : ℝ} (ha : 0 < a) (j : ℕ) :
    (Polynomial.dickson 2 a j).roots =
      Multiset.map
        (fun h : ℕ ↦ 2 * Real.sqrt a * Real.cos ((h : ℝ) / (j + 1) * Real.pi))
        (Finset.Icc 1 j).val := by
  let f : ℕ → ℝ := fun h ↦ 2 * Real.sqrt a * Real.cos ((h : ℝ) / (j + 1) * Real.pi)
  have hinj : Set.InjOn f (Finset.Icc 1 j : Set ℕ) := (dicksonRoot_strictAntiOn a ha j).injOn
  have hroots : (Polynomial.dickson 2 a j).roots = ((Finset.Icc 1 j).image f).val := by
    refine Polynomial.roots_eq_of_degree_eq_card (fun x hx ↦ ?_) ?_
    · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hx
      exact (eval_dickson_two_eq_zero_iff ha j (f h)).mpr ⟨h, hh, rfl⟩
    · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel,
        Polynomial.degree_eq_natDegree (dickson_two_ne_zero a j),
        natDegree_dickson_two]
  rw [hroots]
  exact Finset.image_val_of_injOn hinj

/-- For `0 ≤ a`, `dicksonAbsRootSum a j` equals the sum of absolute values of the multiset of
real roots of `Polynomial.dickson 2 a j`. -/
theorem dicksonAbsRootSum_eq_sum_real_roots {a : ℝ} (ha : 0 ≤ a) (j : ℕ) :
    dicksonAbsRootSum a j = ((Polynomial.dickson 2 a j).roots.map abs).sum := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [dicksonAbsRootSum_zero, Polynomial.dickson_zero]
      norm_num
    · rw [dickson_two_zero_of_one_le j hj1, Polynomial.roots_X_pow, Multiset.map_nsmul,
        Multiset.map_singleton, abs_zero, Multiset.sum_nsmul, Multiset.sum_singleton, nsmul_zero,
        dicksonAbsRootSum_eq_sum_cos]
      simp
  · rw [dicksonAbsRootSum_eq_sum_cos, abs_of_pos ha_pos, roots_dickson_two_real ha_pos j,
      Multiset.map_map, Function.comp_def]
    rfl

/-- For `0 < a`, `dicksonAbsRootSum a j` equals the sum of absolute values of the multiset of
real roots of `Polynomial.dickson 2 a j`. -/
theorem dicksonAbsRootSum_eq_sum_roots {a : ℝ} (ha : 0 < a) (j : ℕ) :
    dicksonAbsRootSum a j = ((Polynomial.dickson 2 a j).roots.map abs).sum :=
  dicksonAbsRootSum_eq_sum_real_roots ha.le j

private lemma abs_cos_le_half_eq {j h : ℕ} (hh2 : h ≤ j / 2) :
    |Real.cos ((h : ℝ) / (j + 1) * Real.pi)| = Real.cos ((h : ℝ) / (j + 1) * Real.pi) := by
  apply abs_of_nonneg
  apply Real.cos_nonneg_of_mem_Icc
  have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hnonneg : (0 : ℝ) ≤ (h : ℝ) / ((j : ℝ) + 1) * Real.pi :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg h) hj_pos.le) Real.pi_pos.le
  refine ⟨by linarith [Real.pi_pos], ?_⟩
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hj_pos zero_lt_two]
  have h2 : (2 * h : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : 2 * h ≤ j + 1)
  nlinarith [Real.pi_pos]

private lemma abs_cos_refl_eq {j r : ℕ} (hr2 : r ≤ j / 2) :
    |Real.cos (((j + 1 - r : ℕ) : ℝ) / (j + 1) * Real.pi)| =
      Real.cos ((r : ℝ) / (j + 1) * Real.pi) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hsub : ((j + 1 - r : ℕ) : ℝ) = (j : ℝ) + 1 - (r : ℝ) := by
    exact_mod_cast Nat.cast_sub (by omega : r ≤ j + 1)
  have hang :
      ((j + 1 - r : ℕ) : ℝ) / ((j : ℝ) + 1) * Real.pi =
        Real.pi - (r : ℝ) / ((j : ℝ) + 1) * Real.pi := by
    rw [hsub]
    field_simp [hj_pos.ne']
  rw [hang, Real.cos_pi_sub, abs_neg, abs_cos_le_half_eq hr2]

private lemma sum_abs_cos_eq_two_mul_sum_half (j : ℕ) :
    ∑ h ∈ Finset.Icc 1 j, |Real.cos ((h : ℝ) / (j + 1) * Real.pi)| =
      2 * ∑ h ∈ Finset.Icc 1 (j / 2), Real.cos ((h : ℝ) / (j + 1) * Real.pi) := by
  have hsym :
      ∑ r ∈ Finset.Icc 1 (j / 2), |Real.cos (((j + 1 - r : ℕ) : ℝ) / (j + 1) * Real.pi)| =
        ∑ r ∈ Finset.Icc 1 (j / 2), Real.cos ((r : ℝ) / (j + 1) * Real.pi) :=
    Finset.sum_congr rfl fun r hr ↦ abs_cos_refl_eq (Finset.mem_Icc.mp hr).2
  have hlow :
      ∑ h ∈ Finset.Icc 1 (j / 2), |Real.cos ((h : ℝ) / (j + 1) * Real.pi)| =
        ∑ h ∈ Finset.Icc 1 (j / 2), Real.cos ((h : ℝ) / (j + 1) * Real.pi) :=
    Finset.sum_congr rfl fun h hh ↦ abs_cos_le_half_eq (Finset.mem_Icc.mp hh).2
  have himg :
      ∑ h ∈ (Finset.Icc 1 (j / 2)).image (fun r ↦ j + 1 - r),
        |Real.cos ((h : ℝ) / (j + 1) * Real.pi)| =
      ∑ r ∈ Finset.Icc 1 (j / 2), |Real.cos (((j + 1 - r : ℕ) : ℝ) / (j + 1) * Real.pi)| := by
    refine Finset.sum_image fun r₁ hr₁ r₂ hr₂ heq ↦ ?_
    rw [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂
    omega
  have hdisj :
      Disjoint (Finset.Icc 1 (j / 2)) ((Finset.Icc 1 (j / 2)).image (fun r ↦ j + 1 - r)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx2
    rw [Finset.mem_Icc] at hr
    omega
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hpart :
        Finset.Icc 1 (m + m) =
          Finset.Icc 1 ((m + m) / 2) ∪
            (Finset.Icc 1 ((m + m) / 2)).image (fun r ↦ m + m + 1 - r) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hx
        by_cases hxm : x ≤ (m + m) / 2
        · exact Or.inl ⟨hx.1, hxm⟩
        · exact Or.inr ⟨m + m + 1 - x, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨h1, h2⟩ | ⟨r, ⟨hr1, hr2⟩, rfl⟩) <;> omega
    rw [hpart, Finset.sum_union hdisj, hlow, himg, hsym, two_mul]
  · have hnotmem :
        (2 * m + 1) / 2 + 1 ∉
          Finset.Icc 1 ((2 * m + 1) / 2) ∪
            (Finset.Icc 1 ((2 * m + 1) / 2)).image (fun r ↦ 2 * m + 1 + 1 - r) := by
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image, not_or, not_exists, not_and]
      refine ⟨by omega, fun r hr1 hr2 ↦ by omega⟩
    have hpart :
        Finset.Icc 1 (2 * m + 1) =
          insert ((2 * m + 1) / 2 + 1)
            (Finset.Icc 1 ((2 * m + 1) / 2) ∪
              (Finset.Icc 1 ((2 * m + 1) / 2)).image (fun r ↦ 2 * m + 1 + 1 - r)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hx
        rcases lt_trichotomy x ((2 * m + 1) / 2 + 1) with hlt | rfl | hgt
        · exact Or.inr (Or.inl ⟨hx.1, by omega⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨2 * m + 1 + 1 - x, ⟨by omega, by omega⟩, by omega⟩)
      · rintro (rfl | ⟨h1, h2⟩ | ⟨r, ⟨hr1, hr2⟩, rfl⟩) <;> omega
    have hmid :
        |Real.cos ((((2 * m + 1) / 2 + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) + 1) * Real.pi)| = 0 := by
      have harg :
          (((2 * m + 1) / 2 + 1 : ℕ) : ℝ) / (((2 * m + 1 : ℕ) : ℝ) + 1) * Real.pi =
            Real.pi / 2 := by
        have hj2 : ((2 * m + 1 : ℕ) : ℝ) + 1 = 2 * ((((2 * m + 1) / 2 + 1 : ℕ) : ℝ)) := by
          exact_mod_cast (by omega : 2 * m + 1 + 1 = 2 * ((2 * m + 1) / 2 + 1))
        rw [hj2]
        field_simp
      rw [harg, Real.cos_pi_div_two, abs_zero]
    rw [hpart, Finset.sum_insert hnotmem, hmid, zero_add, Finset.sum_union hdisj,
      hlow, himg, hsym]
    ring

private lemma two_mul_sin_half_mul_sum_cos (θ : ℝ) (m : ℕ) :
    2 * Real.sin (θ / 2) * ∑ h ∈ Finset.Icc 1 m, Real.cos ((h : ℝ) * θ) =
      Real.sin (((m : ℝ) + 1 / 2) * θ) - Real.sin (θ / 2) := by
  induction m with
  | zero => simp [div_eq_inv_mul]
  | succ m ih =>
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    have hpart : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hstep :
        2 * Real.sin (θ / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) =
          Real.sin ((((m + 1 : ℕ) : ℝ) + 1 / 2) * θ) -
            Real.sin (((m : ℝ) + 1 / 2) * θ) := by
      have ha :
          (((m + 1 : ℕ) : ℝ) + 1 / 2) * θ = ((m + 1 : ℕ) : ℝ) * θ + θ / 2 := by ring
      have hb :
          ((m : ℝ) + 1 / 2) * θ = ((m + 1 : ℕ) : ℝ) * θ - θ / 2 := by push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    rw [hpart, Finset.sum_insert hnotmem, mul_add, hstep, ih]
    ring

private lemma dicksonAbsRootSum_eq_formula (a : ℝ) (j : ℕ) :
    dicksonAbsRootSum a j =
      2 * Real.sqrt |a| *
        (Real.sin ((((j / 2 : ℕ) : ℝ) + 1 / 2) * (Real.pi / (j + 1))) /
            Real.sin (Real.pi / (2 * j + 2)) - 1) := by
  have hsqrt_nonneg : 0 ≤ 2 * Real.sqrt |a| := by positivity
  have h1 :
      dicksonAbsRootSum a j =
        2 * Real.sqrt |a| * ∑ h ∈ Finset.Icc 1 j, |Real.cos ((h : ℝ) / (j + 1) * Real.pi)| := by
    rw [dicksonAbsRootSum_eq_sum_cos, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ ↦ by rw [abs_mul, abs_of_nonneg hsqrt_nonneg]
  rw [h1, sum_abs_cos_eq_two_mul_sum_half]
  congr 1
  set θ : ℝ := Real.pi / ((j : ℝ) + 1)
  have hθ_half : θ / 2 = Real.pi / (2 * (j : ℝ) + 2) := by
    dsimp only [θ]
    field_simp
  have hsin_pos : 0 < Real.sin (θ / 2) := by
    rw [hθ_half]
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    have hgt : (1 : ℝ) < 2 * (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    exact div_lt_self Real.pi_pos hgt
  have htel :
      2 * Real.sin (θ / 2) * ∑ h ∈ Finset.Icc 1 (j / 2), Real.cos ((h : ℝ) * θ) =
        Real.sin ((((j / 2 : ℕ) : ℝ) + 1 / 2) * θ) - Real.sin (θ / 2) :=
    two_mul_sin_half_mul_sum_cos θ (j / 2)
  have hsum_eq :
      (∑ h ∈ Finset.Icc 1 (j / 2), Real.cos ((h : ℝ) / ((j : ℝ) + 1) * Real.pi)) =
        ∑ h ∈ Finset.Icc 1 (j / 2), Real.cos ((h : ℝ) * θ) :=
    Finset.sum_congr rfl fun h _ ↦ by dsimp only [θ]; ring_nf
  rw [hsum_eq, ← hθ_half, eq_sub_iff_add_eq, eq_div_iff hsin_pos.ne']
  linarith

/-- Universal closed-form sum of absolute values of complex roots of
`Polynomial.dickson 2 (a : ℂ) j` for odd `j` and any `a : ℝ`. -/
theorem dicksonAbsRootSum_of_odd_abs (a : ℝ) {j : ℕ} (hj : Odd j) :
    dicksonAbsRootSum a j =
      2 * Real.sqrt |a| * (Real.cot (Real.pi / (2 * j + 2)) - 1) := by
  rw [dicksonAbsRootSum_eq_formula]
  congr 2
  have hang :
      (((j / 2 : ℕ) : ℝ) + 1 / 2) * (Real.pi / ((j : ℝ) + 1)) =
        Real.pi / 2 - Real.pi / (2 * (j : ℝ) + 2) := by
    have hj2 : 2 * (j / 2) + 1 = j := Nat.two_mul_div_two_add_one_of_odd hj
    have hcast : (2 : ℝ) * ((j / 2 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast hj2
    have hj_ne : (j : ℝ) + 1 ≠ 0 := by positivity
    have h2j_ne : 2 * (j : ℝ) + 2 ≠ 0 := by positivity
    rw [← hcast]
    field_simp [hj_ne, h2j_ne]
    ring
  rw [hang, Real.sin_pi_div_two_sub, Real.cot_eq_cos_div_sin]

/-- Universal closed-form sum of absolute values of complex roots of
`Polynomial.dickson 2 (a : ℂ) j` for even `j` and any `a : ℝ`. -/
theorem dicksonAbsRootSum_of_even_abs (a : ℝ) {j : ℕ} (hj : Even j) :
    dicksonAbsRootSum a j =
      2 * Real.sqrt |a| * ((Real.sin (Real.pi / (2 * j + 2)))⁻¹ - 1) := by
  rw [dicksonAbsRootSum_eq_formula]
  congr 2
  have hang :
      (((j / 2 : ℕ) : ℝ) + 1 / 2) * (Real.pi / ((j : ℝ) + 1)) = Real.pi / 2 := by
    have hj2 : 2 * (j / 2) = j := Nat.two_mul_div_two_of_even hj
    have hcast : (2 : ℝ) * ((j / 2 : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast hj2
    have hj_ne : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [← hcast]
    field_simp [hj_ne]
  rw [hang, Real.sin_pi_div_two, one_div]

/-- Closed-form sum of absolute values of roots of `Polynomial.dickson 2 a j` for `0 ≤ a` and
odd `j`. -/
theorem dicksonAbsRootSum_of_odd {a : ℝ} (ha : 0 ≤ a) {j : ℕ} (hj : Odd j) :
    dicksonAbsRootSum a j =
      2 * Real.sqrt a * (Real.cot (Real.pi / (2 * j + 2)) - 1) := by
  rw [dicksonAbsRootSum_of_odd_abs a hj, abs_of_nonneg ha]

/-- Closed-form sum of absolute values of roots of `Polynomial.dickson 2 a j` for `0 ≤ a` and
even `j`. -/
theorem dicksonAbsRootSum_of_even {a : ℝ} (ha : 0 ≤ a) {j : ℕ} (hj : Even j) :
    dicksonAbsRootSum a j =
      2 * Real.sqrt a * ((Real.sin (Real.pi / (2 * j + 2)))⁻¹ - 1) := by
  rw [dicksonAbsRootSum_of_even_abs a hj, abs_of_nonneg ha]

/-- Concrete evaluation at `a = -1` and `j = 2`: `E_2(x, -1) = x^2 + 1` has roots `±i`, so
`dicksonAbsRootSum (-1) 2 = 2`. -/
theorem dicksonAbsRootSum_neg_one_two : dicksonAbsRootSum (-1) 2 = 2 := by
  rw [dicksonAbsRootSum_of_even_abs (-1) even_two, abs_neg, abs_one, Real.sqrt_one]
  have hsin : Real.sin (Real.pi / (2 * (2 : ℕ) + 2)) = 1 / 2 := by
    have hang : Real.pi / (2 * (2 : ℕ) + 2) = Real.pi / 6 := by push_cast; ring
    rw [hang, Real.sin_pi_div_six]
  rw [hsin]
  norm_num

/-- At `a = -1 < 0` and `j = 2`, no complex square root `w` of `-1` satisfies
`2 * w * (csc(π / 6) - 1) = dicksonAbsRootSum (-1) 2` (which is real and equals `2`). -/
theorem not_exists_sq_eq_neg_one_dicksonAbsRootSum_formula :
    ¬ ∃ w : ℂ, w ^ 2 = -1 ∧
      2 * w * ((Complex.sin (Real.pi / (2 * 2 + 2)))⁻¹ - 1) =
        (dicksonAbsRootSum (-1) 2 : ℂ) := by
  rintro ⟨w, hw_sq, hw_eq⟩
  rw [dicksonAbsRootSum_neg_one_two] at hw_eq
  have hsin : Complex.sin (Real.pi / (2 * 2 + 2)) = 1 / 2 := by
    have hang : (Real.pi : ℂ) / (2 * 2 + 2) = ((Real.pi / 6 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hang, ← Complex.ofReal_sin, Real.sin_pi_div_six]
    norm_num
  rw [hsin] at hw_eq
  norm_num at hw_eq
  rw [hw_eq] at hw_sq
  norm_num at hw_sq

end BetheTreeDicksonAbsRootSum

/-! ### 6. Graph Energy of Bethe Trees (Theorem 4) and Concrete Witnesses -/

section BetheTreeEnergy

/-- Trigonometric coefficient $f_j$ in the graph energy formula for Bethe trees
$\mathcal{B}_{d, k}$ (`d ≥ 3`). -/
noncomputable def betheEnergyCoeff (j : ℕ) : ℝ :=
  if Odd j then
    2 * (Real.sin (Real.pi / (2 * j + 4)))⁻¹ - 2 * Real.cot (Real.pi / (2 * j + 2))
  else
    2 * Real.cot (Real.pi / (2 * j + 4)) - 2 * (Real.sin (Real.pi / (2 * j + 2)))⁻¹

/-- Definitional expansion of `betheEnergyCoeff`. -/
theorem betheEnergyCoeff_def (j : ℕ) :
    betheEnergyCoeff j =
      if Odd j then
        2 * (Real.sin (Real.pi / (2 * j + 4)))⁻¹ - 2 * Real.cot (Real.pi / (2 * j + 2))
      else
        2 * Real.cot (Real.pi / (2 * j + 4)) - 2 * (Real.sin (Real.pi / (2 * j + 2)))⁻¹ := by rfl

/-- Evaluation of `betheEnergyCoeff j` when `j` is odd. -/
theorem betheEnergyCoeff_of_odd {j : ℕ} (hj : Odd j) :
    betheEnergyCoeff j =
      2 * (Real.sin (Real.pi / (2 * j + 4)))⁻¹ - 2 * Real.cot (Real.pi / (2 * j + 2)) := by
  simp [betheEnergyCoeff_def, hj]

/-- Evaluation of `betheEnergyCoeff j` when `j` is even. -/
theorem betheEnergyCoeff_of_even {j : ℕ} (hj : Even j) :
    betheEnergyCoeff j =
      2 * Real.cot (Real.pi / (2 * j + 4)) - 2 * (Real.sin (Real.pi / (2 * j + 2)))⁻¹ := by
  simp [betheEnergyCoeff_def, Nat.not_odd_iff_even.mpr hj]

/-- Step difference $\Psi(E_{j+1}(x, a)) - \Psi(E_j(x, a)) = f_j \sqrt{|a|}$. -/
theorem dicksonAbsRootSum_succ_sub (a : ℝ) (j : ℕ) :
    dicksonAbsRootSum a (j + 1) - dicksonAbsRootSum a j = betheEnergyCoeff j * Real.sqrt |a| := by
  have hcast : 2 * ((j + 1 : ℕ) : ℝ) + 2 = 2 * (j : ℝ) + 4 := by
    push_cast
    ring
  rcases Nat.even_or_odd j with hev | hodd
  · rw [dicksonAbsRootSum_of_odd_abs a (hev.add_odd odd_one), dicksonAbsRootSum_of_even_abs a hev,
      betheEnergyCoeff_of_even hev, hcast]
    ring
  · rw [dicksonAbsRootSum_of_even_abs a (hodd.add_odd odd_one), dicksonAbsRootSum_of_odd_abs a hodd,
      betheEnergyCoeff_of_odd hodd, hcast]
    ring

private lemma sum_abs_roots_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hne : ∏ i ∈ s, f i ≠ 0) :
    (((∏ i ∈ s, f i).roots.map abs).sum) = ∑ i ∈ s, ((f i).roots.map abs).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hne ⊢
    rw [Polynomial.roots_mul hne, Multiset.map_add, Multiset.sum_add, Finset.sum_insert ha,
      ih (right_ne_zero_of_mul hne)]

/-- Decomposition of `(betheTree d k hd).energy` in terms of `dicksonAbsRootSum` along the
Rojo–Soto characteristic polynomial factorization. -/
theorem energy_betheTree_eq_sum_dicksonAbsRootSum (d k : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k) :
    (betheTree d k hd).energy =
      dicksonAbsRootSum (d - 1) k +
        ∑ j ∈ Finset.Ico 1 k,
          (((d - 2) * (d - 1) ^ (k - 1 - j) : ℕ) : ℝ) * dicksonAbsRootSum (d - 1) j := by
  have ha : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hcast : (((d - 1 : ℕ) : ℝ)) = (d : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
  have hmonic : ((betheTree d k hd).adjMatrix ℝ).charpoly.Monic := Matrix.charpoly_monic _
  have hchar := charpoly_adjMatrix_betheTree d k hd hk ℝ
  rw [hcast] at hchar
  have hmap :
      Multiset.map (fun i ↦ |(betheTree d k hd).adjEigenvalues i|) Finset.univ.val =
        (Multiset.map (betheTree d k hd).adjEigenvalues Finset.univ.val).map abs := by
    rw [Multiset.map_map]
    rfl
  rw [energy_def, ← Finset.sum_map_val, hmap,
    ← roots_charpoly_adjMatrix_real, hchar,
    Polynomial.roots_mul (hchar ▸ hmonic.ne_zero), Multiset.map_add, Multiset.sum_add,
    sum_abs_roots_prod _ _ (right_ne_zero_of_mul (hchar ▸ hmonic.ne_zero)),
    dicksonAbsRootSum_eq_sum_roots ha k]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.roots_pow, Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul,
    dicksonAbsRootSum_eq_sum_roots ha j]

/-- Closed-form graph energy of the Bethe tree $\mathcal{B}_{d, k}$ for `3 ≤ d` and `1 ≤ k`. -/
theorem energy_betheTree_of_three_le {d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k) :
    (betheTree d k (by omega)).energy =
      ∑ j ∈ Finset.Icc 1 (k - 1), betheEnergyCoeff j * (d - 1 : ℝ) ^ ((k : ℝ) - 1 / 2 - j) := by
  rw [energy_betheTree_eq_sum_dicksonAbsRootSum d k (by omega) hk]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
  set q : ℝ := (d : ℝ) - 1
  have hq_pos : 0 < q := by
    dsimp only [q]
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd2 : (((d - 2 : ℕ) : ℝ)) = q - 1 := by
    dsimp only [q]
    have : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by exact_mod_cast Nat.cast_sub (by omega)
    linarith
  have hd1 : (((d - 1 : ℕ) : ℝ)) = q := by
    dsimp only [q]
    exact_mod_cast Nat.cast_sub (by omega)
  have hIco : Finset.Ico 1 k = Finset.Icc 1 (k - 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, show k - 1 + 1 = k by omega]
  rw [hIco]
  have hsplit :
      (∑ j ∈ Finset.Icc 1 (k - 1),
          (((d - 2) * (d - 1) ^ (k - 1 - j) : ℕ) : ℝ) * dicksonAbsRootSum q j) =
        (∑ j ∈ Finset.Icc 1 (k - 1), q ^ (k - j) * dicksonAbsRootSum q j) -
          ∑ j ∈ Finset.Icc 1 (k - 1), q ^ (k - 1 - j) * dicksonAbsRootSum q j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    push_cast
    rw [hd2, hd1, show k - j = (k - 1 - j) + 1 by omega, pow_succ]
    ring
  have hshift :
      (∑ j ∈ Finset.Icc 1 (k - 1), q ^ (k - j) * dicksonAbsRootSum q j) =
        ∑ j ∈ Finset.Icc 0 (k - 2), q ^ (k - 1 - j) * dicksonAbsRootSum q (j + 1) := by
    refine Finset.sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun i hi ↦ by
        rw [Finset.mem_Icc] at hi
        exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        rw [show k - 1 - (j - 1) = k - j by omega, show j - 1 + 1 = j by omega])
  have htop :
      dicksonAbsRootSum q k +
        ∑ j ∈ Finset.Icc 0 (k - 2), q ^ (k - 1 - j) * dicksonAbsRootSum q (j + 1) =
      ∑ j ∈ Finset.Icc 1 (k - 1), q ^ (k - 1 - j) * dicksonAbsRootSum q (j + 1) := by
    have h0_notmem : (0 : ℕ) ∉ Finset.Icc 1 (k - 1) := by simp
    have h0_part : Finset.Icc 0 (k - 1) = insert 0 (Finset.Icc 1 (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum0 :
        (∑ j ∈ Finset.Icc 0 (k - 1), q ^ (k - 1 - j) * dicksonAbsRootSum q (j + 1)) =
          ∑ j ∈ Finset.Icc 1 (k - 1), q ^ (k - 1 - j) * dicksonAbsRootSum q (j + 1) := by
      rw [h0_part, Finset.sum_insert h0_notmem, zero_add, dicksonAbsRootSum_one, mul_zero,
        zero_add]
    have hk1_notmem : k - 1 ∉ Finset.Icc 0 (k - 2) := by simp; omega
    have hk1_part : Finset.Icc 0 (k - 1) = insert (k - 1) (Finset.Icc 0 (k - 2)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [← hsum0, hk1_part, Finset.sum_insert hk1_notmem, Nat.sub_self, pow_zero, one_mul,
      show k - 1 + 1 = k by omega]
  rw [hsplit, hshift, ← add_sub_assoc, htop, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rw [← mul_sub, dicksonAbsRootSum_succ_sub, abs_of_pos hq_pos,
    show q ^ (k - 1 - j) * (betheEnergyCoeff j * Real.sqrt q) =
      betheEnergyCoeff j * (q ^ (k - 1 - j) * Real.sqrt q) by ring]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hq_pos]
  congr 1
  have hsub : ((k - 1 - j : ℕ) : ℝ) = (k : ℝ) - 1 - (j : ℝ) := by
    have h1 : ((k - 1 - j : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) - (j : ℝ) := by
      simpa using Nat.cast_sub (R := ℝ) hj.2
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hk
    linarith
  linarith

/-- Closed-form graph energy of the Bethe tree $\mathcal{B}_{2, k}$ (`1 ≤ k`). -/
theorem energy_betheTree_two {k : ℕ} (hk : 1 ≤ k) :
    (betheTree 2 k le_rfl).energy =
      if Odd k then
        2 * (Real.cot (Real.pi / (2 * k + 2)) - 1)
      else
        2 * ((Real.sin (Real.pi / (2 * k + 2)))⁻¹ - 1) := by
  rw [energy_betheTree_eq_sum_dicksonAbsRootSum 2 k le_rfl hk]
  simp only [Nat.sub_self, zero_mul, Nat.cast_zero, Finset.sum_const_zero, add_zero]
  norm_num only [Nat.cast_ofNat]
  rcases Nat.even_or_odd k with hev | hodd
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr hev), dicksonAbsRootSum_of_even zero_le_one hev]
    simp
  · rw [ite_eq_left hodd, dicksonAbsRootSum_of_odd zero_le_one hodd]
    simp

/-- Closed-form graph energy of any finite balanced tree `(G, hG, o)` of height `k - 1` (`1 ≤ k`)
and branching vector `betheBranching d k hd` for `3 ≤ d`. -/
theorem energy_of_isBalancedTree_bethe_of_three_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {d k : ℕ}
    (hd : 3 ≤ d) (hk : 1 ≤ k)
    (hbal : hG.IsBalancedTree o (k - 1) (betheBranching d k (by omega))) :
    G.energy =
      ∑ j ∈ Finset.Icc 1 (k - 1), betheEnergyCoeff j * (d - 1 : ℝ) ^ ((k : ℝ) - 1 / 2 - j) := by
  obtain ⟨e⟩ := hbal.nonempty_iso_balancedTree
  simpa only [betheTree_def] using e.energy_eq.trans (energy_betheTree_of_three_le hd hk)

/-- Closed-form graph energy of any finite balanced tree `(G, hG, o)` of height `k - 1` (`1 ≤ k`)
and branching vector `betheBranching 2 k le_rfl`. -/
theorem energy_of_isBalancedTree_bethe_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {k : ℕ} (hk : 1 ≤ k)
    (hbal : hG.IsBalancedTree o (k - 1) (betheBranching 2 k le_rfl)) :
    G.energy =
      if Odd k then
        2 * (Real.cot (Real.pi / (2 * k + 2)) - 1)
      else
        2 * ((Real.sin (Real.pi / (2 * k + 2)))⁻¹ - 1) := by
  obtain ⟨e⟩ := hbal.nonempty_iso_balancedTree
  simpa only [betheTree_def] using e.energy_eq.trans (energy_betheTree_two hk)

/-- Concrete witness: the 1-vertex Bethe tree $\mathcal{B}_{2, 1}$ has energy `0`. -/
theorem energy_betheTree_two_one : (betheTree 2 1 le_rfl).energy = 0 := by
  rw [energy_betheTree_two le_rfl, ite_eq_left odd_one, ← Real.tan_inv_eq_cot]
  norm_num

/-- Concrete witness: the 2-vertex Bethe tree $\mathcal{B}_{2, 2}$ ($K_2$) has energy `2`. -/
theorem energy_betheTree_two_two : (betheTree 2 2 le_rfl).energy = 2 := by
  rw [energy_betheTree_two (by omega), ite_eq_right (by decide)]
  norm_num

/-- Concrete witness: the 3-vertex Bethe tree $\mathcal{B}_{3, 2}$ ($P_3$) has energy
`2 * Real.sqrt 2`. -/
theorem energy_betheTree_three_two :
    (betheTree 3 2 (by omega)).energy = 2 * Real.sqrt 2 := by
  rw [energy_betheTree_of_three_le (by omega) (by omega)]
  simp only [Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton, betheEnergyCoeff_of_odd odd_one,
    Nat.cast_one, Nat.cast_ofNat, ← Real.tan_inv_eq_cot]
  have hsin : Real.sin (Real.pi / (2 * (1 : ℝ) + 4)) = 1 / 2 := by
    have : Real.pi / (2 * (1 : ℝ) + 4) = Real.pi / 6 := by ring
    rw [this, Real.sin_pi_div_six]
  have htan : Real.tan (Real.pi / (2 * (1 : ℝ) + 2)) = 1 := by
    have : Real.pi / (2 * (1 : ℝ) + 2) = Real.pi / 4 := by ring
    rw [this, Real.tan_pi_div_four]
  rw [hsin, htan]
  have hexp : (2 : ℝ) - 1 / 2 - 1 = 1 / 2 := by ring
  rw [hexp, ← Real.sqrt_eq_rpow]
  norm_num

end BetheTreeEnergy

end Papers.arxiv_2203_00090
