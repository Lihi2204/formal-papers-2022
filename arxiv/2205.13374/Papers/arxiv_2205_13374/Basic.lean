module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Counting edges according
   to edge-type in $t$-ary trees", arXiv:2205.13374 (v1), https://arxiv.org/abs/2205.13374.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_13374.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Edge-Type Generating Functions, Lagrange Inversion, and Permutation Symmetry

Formalization of Section 1 ("Introduction") of Helmut Prodinger,
*"Counting edges according to edge-type in $t$-ary trees"* (`arXiv:2205.13374v1`), establishing:
1. The edge-balance identity $a_1 + a_2 + a_3 = n - 1$ for ternary trees ($t = 3$, with child
   slots `leftSlot = 0`, `middleSlot = 1`, `rightSlot = 2` from `Defs.lean`) and
   $\sum_{i=1}^t a_i = n - 1$ for general $t$-ary trees (`Combinatorics.TAryTree t`).
2. The ternary generating function $G = X(1 + y_1 G)(1 + y_2 G)(1 + y_3 G)$ and general $t$-ary
   generating function $G = X \prod_{i=0}^{t-1} (1 + y_i G)$ in
   $(\mathrm{MvPolynomial}\,(\mathrm{Fin}\,t)\,R)\llbracket X \rrbracket$.
3. Exact Lagrange–Bürmann coefficient extraction
   $[X^n] G = \frac{1}{n}[G^{n-1}] \prod_i (1 + y_i G)^n$
   and $[X^n y_1^{a_1} \cdots y_t^{a_t}] G = \frac{1}{n} \binom{n}{a_1} \cdots \binom{n}{a_t}$ (in
   both division-free integer form and exact $\mathbb{Q}$-algebra division form, plus the ternary
   specialization $\frac{1}{n}\binom{n}{a_1}\binom{n}{a_2}\binom{n}{a_3}$ and closed-form
   Vandermonde evaluation $T(n, k) = \frac{1}{n}\binom{n}{k}\binom{2n}{n-1-k}$, OEIS A120986).
4. Permutation symmetry of edge-type counts, both globally and when arbitrary distinct permutations
   $\sigma(p) \in \mathfrak{S}_t$ are applied at different internal nodes $p$.

## Main declarations

- `Papers.arxiv_2205_13374.ternary_edge_sum_eq`, `Papers.arxiv_2205_13374.tAry_edge_sum_eq`:
  ternary and general $t$-ary edge-balance identities $a_1 + a_2 + a_3 = n - 1$.
- `Papers.arxiv_2205_13374.ternaryEdgeSeries_eq`, `Papers.arxiv_2205_13374.tAryEdgeSeries_eq`:
  functional equations $G = X(1 + y_1 G)(1 + y_2 G)(1 + y_3 G)$ and
  $G = X \prod_{i=0}^{t-1} (1 + y_i G)$.
- `Papers.arxiv_2205_13374.nsmul_coeff_tAryEdgeSeries`,
  `Papers.arxiv_2205_13374.coeff_tAryEdgeSeries_eq_div`,
  `Papers.arxiv_2205_13374.mvCoeff_coeff_tAryEdgeSeries_eq_div`,
  `Papers.arxiv_2205_13374.card_tAryTrees_edgeProfile`,
  `Papers.arxiv_2205_13374.card_ternaryTrees_edgeProfile`,
  `Papers.arxiv_2205_13374.card_ternaryTrees_middleEdges`,
  `Papers.arxiv_2205_13374.mul_card_ternaryTrees_middleEdges_eq_choose`,
  `Papers.arxiv_2205_13374.card_ternaryTrees_middleEdges_eq_div`,
  `Papers.arxiv_2205_13374.cast_card_ternaryTrees_middleEdges_eq`: Lagrange inversion and
  exact binomial-product enumeration formulas.
- `Papers.arxiv_2205_13374.card_ternaryTrees_global_perm_invariant`,
  `Papers.arxiv_2205_13374.card_tAryTrees_nodewise_perm_invariant`,
  `Papers.arxiv_2205_13374.card_ternaryTrees_nodewise_middleEdges_invariant`: global and
  node-dependent permutation invariance of edge-type counts.

## Source correspondence

Compiled source `main.tex` (`\section{Introduction}`, lines 61–86):
- Lines 62–63 ($T(n, k) = \frac{1}{n}\binom{n}{k}\binom{2n}{n-1-k}$, OEIS A120986):
  `card_ternaryTrees_middleEdges`, `mul_card_ternaryTrees_middleEdges_eq_choose`,
  `card_ternaryTrees_middleEdges_eq_div`, `cast_card_ternaryTrees_middleEdges_eq`.
- Lines 65–66 ($a_1 + a_2 + a_3 = n - 1$): `ternary_edge_sum_eq`, `tAry_edge_sum_eq`.
- Lines 66–67 (permutation invariance even when different permutations are applied on various
  nodes): `card_ternaryTrees_global_perm_invariant`, `card_tAryTrees_nodewise_perm_invariant`,
  `card_ternaryTrees_nodewise_middleEdges_invariant`.
- Lines 70–76 ($G = x(1+y_1 G)(1+y_2 G)(1+y_3 G)$ and $G = x(1+y_1 G)\cdots(1+y_t G)$):
  `ternaryEdgeSeries_eq`, `tAryEdgeSeries_eq`.
- Lines 78–85 ($[x^n]G = \frac{1}{n}[G^{n-1}](1+y_1 G)^n\cdots(1+y_t G)^n$ and
  $[x^n y_1^{a_1}\cdots y_t^{a_t}]G = \frac{1}{n}\binom{n}{a_1}\cdots\binom{n}{a_t}$):
  `nsmul_coeff_tAryEdgeSeries`, `coeff_tAryEdgeSeries_eq_div`,
  `mvCoeff_coeff_tAryEdgeSeries_eq_div`, `card_tAryTrees_edgeProfile`,
  `card_ternaryTrees_edgeProfile`.

## Formalization Notes

None.
-/

public section

open Finset Combinatorics Combinatorics.TAryTree PowerSeries
open scoped PowerSeries

namespace Papers.arxiv_2205_13374

/-! ### Edge-balance identities -/

/-- For every nonempty ternary tree $T$ with $n$ internal nodes ($n \ge 1$), the numbers of left,
middle, and right internal edges satisfy $a_1 + a_2 + a_3 = n - 1$ (`main.tex` lines 65–66). -/
theorem ternary_edge_sum_eq {tr : TAryTree 3} (htr : tr ≠ .nil) :
    leftEdges tr + middleEdges tr + rightEdges tr = tr.numNodes - 1 := by
  have h := tr.sum_edgeCount_add_one_eq_numNodes htr
  rw [Fin.sum_univ_three] at h
  simp only [leftEdges_def, middleEdges_def, rightEdges_def]
  omega

/-- For every $t$-ary tree $T$, $\sum_{i=0}^{t-1} a_i(T) = |V_{\mathrm{int}}(T)| - 1$. -/
theorem tAry_edge_sum_eq {t : ℕ} (tr : TAryTree t) :
    ∑ i : Fin t, tr.edgeCount i = tr.numNodes - 1 :=
  tr.sum_edgeCount_eq_numNodes_sub_one

/-! ### Section 1 generating functions and Lagrange inversion -/

section GeneratingSeries

variable (R : Type*) [CommRing R]

/-- **Ternary edge-type functional equation** (`main.tex` line 71):
$G = X (1 + y_1 G)(1 + y_2 G)(1 + y_3 G)$ in
$(\mathrm{MvPolynomial}\,(\mathrm{Fin}\,3)\,R)\llbracket X \rrbracket$,
where $y_1, y_2, y_3$ correspond to `MvPolynomial.X 0`, `MvPolynomial.X 1`, `MvPolynomial.X 2`. -/
theorem ternaryEdgeSeries_eq :
    tAryTreeEdgeSeries 3 R =
      X * ((1 + C (MvPolynomial.X 0 : MvPolynomial (Fin 3) R) * tAryTreeEdgeSeries 3 R) *
           (1 + C (MvPolynomial.X 1 : MvPolynomial (Fin 3) R) * tAryTreeEdgeSeries 3 R) *
           (1 + C (MvPolynomial.X 2 : MvPolynomial (Fin 3) R) * tAryTreeEdgeSeries 3 R)) := by
  calc
    tAryTreeEdgeSeries 3 R
      = X * ∏ i : Fin 3,
          (1 + C (MvPolynomial.X i : MvPolynomial (Fin 3) R) * tAryTreeEdgeSeries 3 R) :=
        tAryTreeEdgeSeries_eq_X_mul_prod 3 R
    _ = X * ((1 + C (MvPolynomial.X 0 : MvPolynomial (Fin 3) R) * tAryTreeEdgeSeries 3 R) *
             (1 + C (MvPolynomial.X 1 : MvPolynomial (Fin 3) R) * tAryTreeEdgeSeries 3 R) *
             (1 + C (MvPolynomial.X 2 : MvPolynomial (Fin 3) R) * tAryTreeEdgeSeries 3 R)) := by
        rw [Fin.prod_univ_three, mul_assoc]

/-- **General $t$-ary edge-type functional equation** (`main.tex` line 75):
$G = X \prod_{i=0}^{t-1} (1 + y_i G)$ in
$(\mathrm{MvPolynomial}\,(\mathrm{Fin}\,t)\,R)\llbracket X \rrbracket$. -/
theorem tAryEdgeSeries_eq (t : ℕ) :
    tAryTreeEdgeSeries t R =
      X * ∏ i : Fin t,
        (1 + C (MvPolynomial.X i : MvPolynomial (Fin t) R) * tAryTreeEdgeSeries t R) :=
  tAryTreeEdgeSeries_eq_X_mul_prod t R

/-- **Division-free Lagrange inversion for $[X^n] G$** (`main.tex` line 79):
for every $n \ge 1$ and $t \in \mathbb{N}$,
$n \cdot [X^n] G = [X^{n-1}] \prod_{i=0}^{t-1} (1 + y_i X)^n$. -/
theorem nsmul_coeff_tAryEdgeSeries (t : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    n • coeff n (tAryTreeEdgeSeries t R) =
      coeff (n - 1) (tAryTreeStepPoly t R ^ n) := by
  have h := nsmul_coeff_tAryTreeEdgeSeries_pow t R (le_refl 1) hn
  simpa only [pow_one, one_smul] using h

/-- **Rational-algebra Lagrange inversion for $[X^n] G$** (`main.tex` line 79):
over any commutative $\mathbb{Q}$-algebra $R$ and $n \ge 1$,
$[X^n] G = \frac{1}{n} [X^{n-1}] \prod_{i=0}^{t-1} (1 + y_i X)^n$. -/
theorem coeff_tAryEdgeSeries_eq_div [Algebra ℚ R] (t : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    coeff n (tAryTreeEdgeSeries t R) =
      algebraMap ℚ R (1 / (n : ℚ)) • coeff (n - 1) (tAryTreeStepPoly t R ^ n) := by
  have hZ : (n : ℚ) • coeff n (tAryTreeEdgeSeries t R) =
      coeff (n - 1) (tAryTreeStepPoly t R ^ n) := by
    rw [← algebraMap_smul R (n : ℚ), map_natCast, Algebra.smul_def, map_natCast, ← nsmul_eq_mul]
    exact nsmul_coeff_tAryEdgeSeries R t hn
  have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    coeff n (tAryTreeEdgeSeries t R)
      = (1 / (n : ℚ)) • ((n : ℚ) • coeff n (tAryTreeEdgeSeries t R)) := by
        rw [← mul_smul, one_div_mul_cancel hne, one_smul]
    _ = algebraMap ℚ R (1 / (n : ℚ)) • coeff (n - 1) (tAryTreeStepPoly t R ^ n) := by
        rw [hZ, algebraMap_smul]

/-- **Multivariate Lagrange coefficient extraction** (`main.tex` lines 83–84):
over any commutative $\mathbb{Q}$-algebra $R$, for $n \ge 1$ and $\sum_{i=0}^{t-1} a_i = n - 1$,
$[X^n y_0^{a_0} \cdots y_{t-1}^{a_{t-1}}] G =
\frac{1}{n} \prod_{i=0}^{t-1} \binom{n}{a_i}$. -/
theorem mvCoeff_coeff_tAryEdgeSeries_eq_div [Algebra ℚ R] {t n : ℕ} (hn : 1 ≤ n)
    (a : Fin t → ℕ) (ha : ∑ i : Fin t, a i = n - 1) :
    (coeff n (tAryTreeEdgeSeries t R)).coeff (Finsupp.equivFunOnFinite.symm a) =
      algebraMap ℚ R (1 / (n : ℚ)) * ((∏ i : Fin t, n.choose (a i) : ℕ) : R) := by
  rw [mvCoeff_coeff_tAryTreeEdgeSeries t R hn a]
  exact cast_fintypeCard_edgeCounts_eq hn a ha

end GeneratingSeries

/-! ### Exact binomial-product counts for $t$-ary and ternary trees -/

/-- **Exact enumeration of $t$-ary trees by edge-type profile** (`main.tex` line 84):
for $n \ge 1$ and $\sum_{i=0}^{t-1} a_i = n - 1$, the number of ordered $t$-ary trees with $n$
internal nodes and edge counts $a_0, \dots, a_{t-1}$ equals
$\bigl(\prod_{i=0}^{t-1} \binom{n}{a_i}\bigr) / n$,
with $n \mid \prod_{i=0}^{t-1} \binom{n}{a_i}$. -/
theorem card_tAryTrees_edgeProfile {t n : ℕ} (hn : 1 ≤ n) (a : Fin t → ℕ)
    (ha : ∑ i : Fin t, a i = n - 1) :
    Fintype.card { tr : TAryTree t // tr.numNodes = n ∧ tr.edgeCounts = a } =
      (∏ i : Fin t, n.choose (a i)) / n ∧
      n ∣ ∏ i : Fin t, n.choose (a i) :=
  ⟨fintypeCard_edgeCounts_eq_div hn a ha, dvd_prod_choose_of_sum_eq hn a ha⟩

/-- **Exact ternary specialization** (`main.tex` lines 65, 84):
for $n \ge 1$ and $a_1 + a_2 + a_3 = n - 1$, the number of ternary trees with $n$ internal nodes,
$a_1$ left edges, $a_2$ middle edges, and $a_3$ right edges is
$\bigl(\binom{n}{a_1} \binom{n}{a_2} \binom{n}{a_3}\bigr) / n$. -/
theorem card_ternaryTrees_edgeProfile {n : ℕ} (hn : 1 ≤ n) (a₁ a₂ a₃ : ℕ)
    (ha : a₁ + a₂ + a₃ = n - 1) :
    Fintype.card { tr : TAryTree 3 // tr.numNodes = n ∧
        leftEdges tr = a₁ ∧ middleEdges tr = a₂ ∧ rightEdges tr = a₃ } =
      (n.choose a₁ * n.choose a₂ * n.choose a₃) / n := by
  let a : Fin 3 → ℕ := ![a₁, a₂, a₃]
  have ha_sum : ∑ i : Fin 3, a i = n - 1 := by
    simp [a, Fin.sum_univ_three, ha]
  let e : { tr : TAryTree 3 // tr.numNodes = n ∧
        leftEdges tr = a₁ ∧ middleEdges tr = a₂ ∧ rightEdges tr = a₃ } ≃
      { tr : TAryTree 3 // tr.numNodes = n ∧ tr.edgeCounts = a } :=
    { toFun x := ⟨x.1, x.2.1, by
        ext i
        fin_cases i
        · exact x.2.2.1
        · exact x.2.2.2.1
        · exact x.2.2.2.2⟩
      invFun y := ⟨y.1, y.2.1,
        congrFun y.2.2 0, congrFun y.2.2 1, congrFun y.2.2 2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Fintype.card_congr e, fintypeCard_edgeCounts_eq_div hn a ha_sum]
  simp [a, Fin.prod_univ_three, mul_assoc]

/-- The marginal count $T(n, k)$ of ternary trees with $n \ge 1$ internal nodes and $k$ middle edges
(`main.tex` lines 62–63) equals the sum of $\bigl(\binom{n}{a_1}\binom{n}{k}\binom{n}{a_3}\bigr)/n$
over $a_1 + a_3 = n - 1 - k$. -/
theorem card_ternaryTrees_middleEdges {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Fintype.card { tr : TAryTree 3 // tr.numNodes = n ∧ middleEdges tr = k } =
      ∑ a₁ ∈ Finset.range (n - k),
        (n.choose a₁ * n.choose k * n.choose (n - 1 - k - a₁)) / n := by
  let S := Finset.range (n - k)
  let equivFiber : { tr : TAryTree 3 // tr.numNodes = n ∧ middleEdges tr = k } ≃
      Σ a₁ : ↥S, { tr : TAryTree 3 // tr.numNodes = n ∧
        leftEdges tr = a₁.1 ∧ middleEdges tr = k ∧ rightEdges tr = n - 1 - k - a₁.1 } :=
    { toFun x :=
        have hxn : x.1.numNodes = n := x.2.1
        have hxm : middleEdges x.1 = k := x.2.2
        have hne : x.1 ≠ .nil := (numNodes_pos_iff_ne_nil x.1).mp (by omega)
        have hsum := ternary_edge_sum_eq hne
        have hlt : leftEdges x.1 < n - k := by omega
        have hright : rightEdges x.1 = n - 1 - k - leftEdges x.1 := by omega
        ⟨⟨leftEdges x.1, Finset.mem_range.mpr hlt⟩,
          ⟨x.1, hxn, rfl, hxm, hright⟩⟩
      invFun s := ⟨s.2.1, s.2.2.1, s.2.2.2.2.1⟩
      left_inv _ := rfl
      right_inv s := by
        rcases s with ⟨⟨a₁, ha₁⟩, ⟨tr, h1, h2, h3, h4⟩⟩
        dsimp at h2
        have hfst : (⟨leftEdges tr, Finset.mem_range.mpr (by
            have hne : tr ≠ .nil := (numNodes_pos_iff_ne_nil tr).mp (by omega)
            have hsum := ternary_edge_sum_eq hne
            omega)⟩ : ↥S) = ⟨a₁, ha₁⟩ := Subtype.ext h2
        refine Sigma.ext hfst ?_
        exact Subtype.heq_iff_coe_eq (fun _ ↦ by simp [h2]) |>.mpr rfl }
  rw [Fintype.card_congr equivFiber, Fintype.card_sigma, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  have ha₁_lt : a₁.1 < n - k := Finset.mem_range.mp a₁.2
  exact card_ternaryTrees_edgeProfile hn a₁.1 k (n - 1 - k - a₁.1) (by omega)

/-- **Closed-form Vandermonde identity for $T(n, k)$ (division-free integer form)**
(`main.tex` lines 62–63, OEIS A120986): for $n \ge 1$ and $0 \le k < n$,
$n \cdot T(n, k) = \binom{n}{k} \binom{2n}{n - 1 - k}$. -/
theorem mul_card_ternaryTrees_middleEdges_eq_choose {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    n * Fintype.card { tr : TAryTree 3 // tr.numNodes = n ∧ middleEdges tr = k } =
      n.choose k * (2 * n).choose (n - 1 - k) := by
  rw [card_ternaryTrees_middleEdges hn k, Finset.mul_sum]
  have hterm : ∀ a₁ ∈ Finset.range (n - k),
      n * ((n.choose a₁ * n.choose k * n.choose (n - 1 - k - a₁)) / n) =
        n.choose k * (n.choose a₁ * n.choose (n - 1 - k - a₁)) := by
    intro a₁ ha₁
    have ha₁_lt : a₁ < n - k := Finset.mem_range.mp ha₁
    let a : Fin 3 → ℕ := ![a₁, k, n - 1 - k - a₁]
    have ha_sum : ∑ i : Fin 3, a i = n - 1 := by
      simp only [a, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      omega
    have hdvd : n ∣ n.choose a₁ * n.choose k * n.choose (n - 1 - k - a₁) := by
      simpa only [a, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_assoc] using
        dvd_prod_choose_of_sum_eq hn a ha_sum
    rw [Nat.mul_div_cancel' hdvd]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hrange : n - k = (n - 1 - k) + 1 := by omega
  rw [hrange, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ n.choose i * n.choose j),
    ← Nat.add_choose_eq, two_mul]

/-- **Closed-form integer-division formula for $T(n, k)$**
(`main.tex` lines 62–63, OEIS A120986): for $n \ge 1$ and $0 \le k < n$,
$T(n, k) = \bigl(\binom{n}{k} \binom{2n}{n - 1 - k}\bigr) / n$. -/
theorem card_ternaryTrees_middleEdges_eq_div {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    Fintype.card { tr : TAryTree 3 // tr.numNodes = n ∧ middleEdges tr = k } =
      (n.choose k * (2 * n).choose (n - 1 - k)) / n := by
  rw [← mul_card_ternaryTrees_middleEdges_eq_choose hn hk, Nat.mul_div_cancel_left _ (by omega)]

/-- **Closed-form $\mathbb{Q}$-algebra formula for $T(n, k)$**
(`main.tex` lines 62–63, OEIS A120986): over any commutative $\mathbb{Q}$-algebra $R$, for $n \ge 1$
and $0 \le k < n$,
$T(n, k) = \frac{1}{n} \binom{n}{k} \binom{2n}{n - 1 - k}$. -/
theorem cast_card_ternaryTrees_middleEdges_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    (Fintype.card { tr : TAryTree 3 // tr.numNodes = n ∧ middleEdges tr = k } : R) =
      algebraMap ℚ R (1 / (n : ℚ)) * ((n.choose k * (2 * n).choose (n - 1 - k) : ℕ) : R) := by
  have hnR : ((n : ℕ) : R) = algebraMap ℚ R (n : ℚ) := by simp
  have hmul : ((n : ℕ) : R) *
      (Fintype.card { tr : TAryTree 3 // tr.numNodes = n ∧ middleEdges tr = k } : R) =
      ((n.choose k * (2 * n).choose (n - 1 - k) : ℕ) : R) := by
    have hZ := congrArg (Nat.cast (R := R)) (mul_card_ternaryTrees_middleEdges_eq_choose hn hk)
    simpa only [Nat.cast_mul] using hZ
  have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    (Fintype.card { tr : TAryTree 3 // tr.numNodes = n ∧ middleEdges tr = k } : R)
      = algebraMap ℚ R (1 / (n : ℚ)) * (((n : ℕ) : R) *
          (Fintype.card { tr : TAryTree 3 // tr.numNodes = n ∧ middleEdges tr = k } : R)) := by
        rw [← mul_assoc, hnR, ← map_mul, one_div_mul_cancel hne, map_one, one_mul]
    _ = algebraMap ℚ R (1 / (n : ℚ)) * ((n.choose k * (2 * n).choose (n - 1 - k) : ℕ) : R) := by
        rw [hmul]

/-! ### Global and node-dependent permutation symmetry of edge types -/

/-- **Global permutation symmetry for ternary trees** (`main.tex` line 66):
every permutation $\pi \in \mathfrak{S}_3$ of $\{\text{left}, \text{middle}, \text{right}\}$
preserves the exact count of ternary trees with $n$ internal nodes and edge profile
$(a_0, a_1, a_2)$. -/
theorem card_ternaryTrees_global_perm_invariant (π : Equiv.Perm (Fin 3)) (n : ℕ) (a : Fin 3 → ℕ) :
    Fintype.card { tr : TAryTree 3 // tr.numNodes = n ∧ tr.edgeCounts = a ∘ π.symm } =
      Fintype.card { tr : TAryTree 3 // tr.numNodes = n ∧ tr.edgeCounts = a } :=
  (Fintype.card_congr (permuteChildrenEquiv π n a)).symm

/-- **Node-dependent permutation symmetry** (`main.tex` lines 66–67):
even when different permutations $\sigma(p) \in \mathfrak{S}_t$ are applied at different internal
nodes $p \in \mathrm{List}(\mathrm{Fin}\,t)$, the number of $t$-ary trees with $n$ internal nodes
and $\sigma$-permuted edge profile `permEdgeCounts σ tr = a` equals the unpermuted count. -/
theorem card_tAryTrees_nodewise_perm_invariant {t : ℕ}
    (σ : List (Fin t) → Equiv.Perm (Fin t)) (n : ℕ) (a : Fin t → ℕ) :
    Fintype.card { tr : TAryTree t // tr.numNodes = n ∧ permEdgeCounts σ tr = a } =
      Fintype.card { tr : TAryTree t // tr.numNodes = n ∧ tr.edgeCounts = a } :=
  fintypeCard_permEdgeCounts_eq σ n a

/-- In particular, for ternary trees, applying arbitrary node-dependent permutations
$\sigma(p) \in \mathfrak{S}_3$ at every internal node preserves the number of trees with $n$
internal nodes and $k$ distinguished edges (`permEdgeCounts σ tr middleSlot = k`). -/
theorem card_ternaryTrees_nodewise_middleEdges_invariant
    (σ : List (Fin 3) → Equiv.Perm (Fin 3)) (n k : ℕ) :
    Fintype.card { tr : TAryTree 3 // tr.numNodes = n ∧ permEdgeCounts σ tr middleSlot = k } =
      Fintype.card { tr : TAryTree 3 // tr.numNodes = n ∧ middleEdges tr = k } := by
  let eAll : { tr : TAryTree 3 // tr.numNodes = n ∧ permEdgeCounts σ tr middleSlot = k } ≃
      { tr : TAryTree 3 // tr.numNodes = n ∧ middleEdges tr = k } :=
    { toFun x :=
        ⟨nodePermuteInvAux σ [] x.1,
          by
            have hinv : nodePermuteChildren σ (nodePermuteInvAux σ [] x.1) = x.1 :=
              nodePermuteChildrenAux_nodePermuteInvAux σ [] x.1
            rw [← numNodes_nodePermuteChildren σ (nodePermuteInvAux σ [] x.1), hinv, x.2.1],
          by
            have hinv : nodePermuteChildren σ (nodePermuteInvAux σ [] x.1) = x.1 :=
              nodePermuteChildrenAux_nodePermuteInvAux σ [] x.1
            have he := permEdgeCountAux_nodePermuteChildrenAux σ []
              (nodePermuteInvAux σ [] x.1) middleSlot
            rw [← nodePermuteChildren_def, hinv] at he
            exact he.symm.trans x.2.2⟩
      invFun y :=
        ⟨nodePermuteChildren σ y.1,
          by simp [y.2.1],
          by
            have he := permEdgeCountAux_nodePermuteChildrenAux σ [] y.1 middleSlot
            rw [permEdgeCounts_apply, nodePermuteChildren_def, he]
            exact y.2.2⟩
      left_inv x := Subtype.ext (nodePermuteChildrenAux_nodePermuteInvAux σ [] x.1)
      right_inv y := Subtype.ext (nodePermuteInvAux_nodePermuteChildrenAux σ [] y.1) }
  exact Fintype.card_congr eAll

end Papers.arxiv_2205_13374
