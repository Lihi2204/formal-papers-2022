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

public import Papers.arxiv_2205_13374.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Ordered Sequences of $t$-Ary Trees Attached to a Giant Root (Section 3)

Formalization of Section 3 (*"Ordered sequences of $t$-ary trees"*) of Helmut Prodinger,
*"Counting edges according to edge-type in $t$-ary trees"* (`arXiv:2205.13374v1`).

## Mathematical content formalized

1. **Ordered sequences of $m$ nonempty $t$-ary trees under an uncounted giant root
   (`GiantRootSequence`):**
   - For $1 \le m < t$, a giant-root ordered sequence consists of $m$ nonempty $t$-ary trees
     $(T_1, \dots, T_m)$ connected to an uncounted giant root by $m$ edges labeled $y_1, \dots, y_m$
     (indices $0, \dots, m - 1$ in `Fin t`).
   - Total internal node count: $n = \sum_{r=1}^m |V_{\mathrm{int}}(T_r)| \ge m$ (the giant root is
     not counted).
   - Total edge count of type $i \in \mathrm{Fin}\,t$:
     $a_i = \mathbf{1}_{i < m} + \sum_{r=1}^m a_i(T_r)$, so $a_i \ge 1$ for $0 \le i < m$ and
     $\sum_{i=0}^{t-1} a_i = m + (n - m) = n$.
2. **Generating series and Lagrange inversion (`giantRootSequenceSeries_eq_monomial_mul_pow`,
   `mvCoeff_coeff_giantRootSequenceSeries_eq_div`):**
   - The multivariate generating series is $y_1 \cdots y_m G(X; y_1, \dots, y_t)^m$.
   - Extracting $[X^n y_1^{a_1} \cdots y_t^{a_t}] (y_1 \cdots y_m G^m) =
     [X^n y_1^{a_1 - 1} \cdots y_m^{a_m - 1} y_{m+1}^{a_{m+1}} \cdots y_t^{a_t}] G^m$
     via Lagrange inversion yields
     \[
       \frac{m}{n} \binom{n}{a_1 - 1} \cdots \binom{n}{a_m - 1}
       \binom{n}{a_{m+1}} \cdots \binom{n}{a_t}
     \]
     (established in division-free integer form, exact integer division form, and rational-algebra
     division form).

## Main declarations

- `Papers.arxiv_2205_13374.GiantRootSequence.one_le_edgeCount_of_lt`,
  `Papers.arxiv_2205_13374.GiantRootSequence.le_numNodes`,
  `Papers.arxiv_2205_13374.GiantRootSequence.sum_edgeCount_eq_numNodes`: node lower bound and
  total edge balance $\sum_{i=0}^{t-1} a_i = n$ for `GiantRootSequence` (defined in `Defs.lean`).
- `Papers.arxiv_2205_13374.GiantRootSequence.equivTupleShifted`: bijection between giant-root
  sequences and $m$-tuples of nonempty $t$-ary trees with shifted edge counts.
- `Papers.arxiv_2205_13374.giantRootSequenceSeries_eq_monomial_mul_pow`,
  `Papers.arxiv_2205_13374.mvCoeff_coeff_giantRootSequenceSeries_eq_div`: generating function
  $y_1 \cdots y_m G^m$ and Lagrange coefficient extraction.
- `Papers.arxiv_2205_13374.mul_card_giantRootSequence_edgeProfile`,
  `Papers.arxiv_2205_13374.card_giantRootSequence_edgeProfile_eq_div`,
  `Papers.arxiv_2205_13374.cast_card_giantRootSequence_edgeProfile_eq`: exact enumeration formula
  $\frac{m}{n} \binom{n}{a_1 - 1} \cdots \binom{n}{a_m - 1}
  \binom{n}{a_{m+1}} \cdots \binom{n}{a_t}$ (`main.tex` line 130).

## Source correspondence

Compiled source `main.tex`
(`\section{Ordered sequences of $t$-ary trees}`, lines 125–131):
- Lines 127–128 ($m$ $t$-ary trees under an uncounted giant root, $1 \le m < t$, giant-root edges
  labeled $y_1, \dots, y_m$): `GiantRootSequence`, `GiantRootSequence.numNodes`,
  `GiantRootSequence.edgeCount`, `GiantRootSequence.edgeCounts`.
- Lines 128–131 (Lagrange inversion formula
  $\frac{m}{n}\binom{n}{a_1-1}\cdots\binom{n}{a_m-1}\binom{n}{a_{m+1}}\cdots\binom{n}{a_t}$):
  `giantRootSequenceSeries_eq_monomial_mul_pow`,
  `mvCoeff_coeff_giantRootSequenceSeries_eq_div`,
  `mul_card_giantRootSequence_edgeProfile`,
  `card_giantRootSequence_edgeProfile_eq_div`,
  `cast_card_giantRootSequence_edgeProfile_eq`.

## Formalization Notes

None.
-/

public section

open Finset Combinatorics Combinatorics.TAryTree PowerSeries
open scoped PowerSeries

namespace Papers.arxiv_2205_13374

namespace GiantRootSequence

variable {t m : ℕ}

/-- For `i < m`, the giant-root edge of label $y_i$ ensures `1 ≤ s.edgeCount i`. -/
theorem one_le_edgeCount_of_lt (s : GiantRootSequence t m) {i : Fin t} (hi : (i : ℕ) < m) :
    1 ≤ s.edgeCount i := by
  rw [edgeCount_def, ite_eq_left hi]
  omega

/-- Every giant-root sequence of `m` nonempty trees has `m ≤ s.numNodes`. -/
theorem le_numNodes (s : GiantRootSequence t m) : m ≤ s.numNodes := by
  have h1 : ∀ r : Fin m, 1 ≤ (s.trees r).numNodes := fun r ↦
    (one_le_numNodes_iff_ne_nil (s.trees r)).mpr (s.nonempty r)
  calc
    m = ∑ _ : Fin m, 1 := by simp
    _ ≤ ∑ r : Fin m, (s.trees r).numNodes := Finset.sum_le_sum fun r _ ↦ h1 r

/-- When `m ≤ t`, the total number of edges across all types `i : Fin t` equals `s.numNodes`
(`m` giant-root edges plus `n - m` internal tree edges). -/
theorem sum_edgeCount_eq_numNodes (hm : m ≤ t) (s : GiantRootSequence t m) :
    ∑ i : Fin t, s.edgeCount i = s.numNodes := by
  simp only [edgeCount_def, Finset.sum_add_distrib]
  have hroot : (∑ i : Fin t, if (i : ℕ) < m then 1 else 0) = m := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < m then 1 else 0), ← Finset.sum_filter,
      Finset.sum_const, smul_eq_mul, mul_one,
      show (Finset.range t).filter (· < m) = Finset.range m from by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega,
      Finset.card_range]
  have htrees : (∑ i : Fin t, ∑ r : Fin m, (s.trees r).edgeCount i) = s.numNodes - m := by
    rw [Finset.sum_comm]
    have hpt : ∀ r : Fin m, (∑ i : Fin t, (s.trees r).edgeCount i) + 1 = (s.trees r).numNodes :=
      fun r ↦ (s.trees r).sum_edgeCount_add_one_eq_numNodes (s.nonempty r)
    have hsum : (∑ r : Fin m, ∑ i : Fin t, (s.trees r).edgeCount i) + m = s.numNodes := by
      have h := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin m)) = Finset.univ)
        fun r _ ↦ hpt r
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at h
      exact h
    omega
  have hle := s.le_numNodes
  omega

/-- Finiteness of giant-root sequences with `numNodes = n` and `edgeCounts = a`. -/
instance instFiniteEdgeCountsEq (t m n : ℕ) (a : Fin t → ℕ) :
    Finite { s : GiantRootSequence t m // s.numNodes = n ∧ s.edgeCounts = a } :=
  Finite.of_injective
    (fun x : { s : GiantRootSequence t m // s.numNodes = n ∧ s.edgeCounts = a } ↦
      (⟨x.1, x.2.1⟩ : { s : GiantRootSequence t m // s.numNodes = n }))
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

noncomputable instance instFintypeEdgeCountsEq (t m n : ℕ) (a : Fin t → ℕ) :
    Fintype { s : GiantRootSequence t m // s.numNodes = n ∧ s.edgeCounts = a } :=
  Fintype.ofFinite _

/-- Equivalence between giant-root sequences of node count `n` and edge profile `a`
(when `1 ≤ a i` for `i < m`) and `m`-tuples of nonempty $t$-ary trees with node count `n` and
shifted edge profile `b i = if i < m then a i - 1 else a i`. -/
def equivTupleShifted (n : ℕ) (a : Fin t → ℕ)
    (ha_pos : ∀ i : Fin t, (i : ℕ) < m → 1 ≤ a i) :
    { s : GiantRootSequence t m // s.numNodes = n ∧ s.edgeCounts = a } ≃
      { fs : Fin m → TAryTree t //
        (∀ r : Fin m, fs r ≠ .nil) ∧
        (∑ r : Fin m, (fs r).numNodes) = n ∧
        (fun i : Fin t ↦ ∑ r : Fin m, (fs r).edgeCount i) =
          fun i : Fin t ↦ if (i : ℕ) < m then a i - 1 else a i } where
  toFun x := ⟨x.1.trees, x.1.nonempty, x.2.1, by
    ext i
    have hi := congrFun x.2.2 i
    rw [edgeCounts_apply, edgeCount_def] at hi
    by_cases him : (i : ℕ) < m
    · rw [ite_eq_left him] at hi ⊢
      omega
    · rw [ite_eq_right him] at hi ⊢
      omega⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, y.2.2.1, by
    ext i
    have hi := congrFun y.2.2.2 i
    rw [edgeCounts_apply, edgeCount_def]
    dsimp only
    by_cases him : (i : ℕ) < m
    · have h1 := ha_pos i him
      rw [ite_eq_left him] at hi ⊢
      omega
    · rw [ite_eq_right him] at hi ⊢
      omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

end GiantRootSequence

/-! ### Generating series $y_1 \cdots y_m G^m$ and Lagrange enumeration formula -/

section Enumeration

/-- **Generating series identity (`main.tex` lines 128–129):**
for $1 \le m$, the generating function of giant-root ordered sequences of $m$ nonempty $t$-ary
trees equals $\bigl(\prod_{i < m} y_i\bigr) \, G(X; y_0, \dots, y_{t-1})^m$ (which specializes to
$y_0 \cdots y_{m-1} G^m$ when $1 \le m < t$). -/
theorem giantRootSequenceSeries_eq_monomial_mul_pow {t m : ℕ} (hm1 : 1 ≤ m)
    (R : Type*) [CommRing R] :
    giantRootSequenceSeries t m R =
      C (∏ i : Fin t, if (i : ℕ) < m then (MvPolynomial.X i : MvPolynomial (Fin t) R) else 1) *
        tAryTreeEdgeSeries t R ^ m := by
  ext n
  cases n with
  | zero =>
    rw [giantRootSequenceSeries_def]
    simp [zero_pow (by omega : m ≠ 0)]
  | succ k =>
    rw [giantRootSequenceSeries_def]
    simp only [coeff_mk, Nat.succ_ne_zero, ↓reduceIte, coeff_C_mul]
    rw [coeff_tAryTreeEdgeSeries_pow, Finset.mul_sum]
    let S := (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 (k + 1)).filter
      (fun d : Fin m → ℕ ↦ ∑ r : Fin m, d r = k + 1)
    let eSeq : { s : GiantRootSequence t m // s.numNodes = k + 1 } ≃
        Σ d : ↥S, ∀ r : Fin m, { tr : TAryTree t // tr.numNodes = d.1 r } :=
      { toFun s :=
          ⟨⟨fun r ↦ (s.1.trees r).numNodes, by
              refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r ↦ Finset.mem_Icc.mpr ?_,
                s.2⟩
              have hpos : 0 < (s.1.trees r).numNodes :=
                (numNodes_pos_iff_ne_nil _).mpr (s.1.nonempty r)
              have hle : (s.1.trees r).numNodes ≤ ∑ u : Fin m, (s.1.trees u).numNodes :=
                Finset.single_le_sum (f := fun u ↦ (s.1.trees u).numNodes)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
              have hs2 : ∑ u : Fin m, (s.1.trees u).numNodes = k + 1 := s.2
              omega⟩,
            fun r ↦ ⟨s.1.trees r, rfl⟩⟩
        invFun x :=
          ⟨⟨fun r ↦ (x.2 r).1, fun r ↦ by
              have hd := Finset.mem_filter.mp x.1.2
              rw [← numNodes_pos_iff_ne_nil, (x.2 r).2]
              exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hd.1 r)).1⟩,
            by
              simp only [GiantRootSequence.numNodes_def, fun r ↦ (x.2 r).2]
              exact (Finset.mem_filter.mp x.1.2).2⟩
        left_inv _ := rfl
        right_inv x := by
          rcases x with ⟨⟨d, hd⟩, f⟩
          have hfst : (⟨fun r ↦ (f r).1.numNodes, by
              refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r ↦ Finset.mem_Icc.mpr ?_,
                by simp_rw [fun r ↦ (f r).2]; exact (Finset.mem_filter.mp hd).2⟩
              have hpos : 0 < (f r).1.numNodes := by
                rw [(f r).2]
                exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd).1 r)).1
              have hle : (f r).1.numNodes ≤ ∑ u : Fin m, (f u).1.numNodes :=
                Finset.single_le_sum (f := fun u ↦ (f u).1.numNodes)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
              have hsum : ∑ u : Fin m, (f u).1.numNodes = k + 1 := by
                simp_rw [fun u ↦ (f u).2]
                exact (Finset.mem_filter.mp hd).2
              omega⟩ : ↥S) = ⟨d, hd⟩ := by
            ext r
            exact (f r).2
          refine Sigma.ext hfst (Function.hfunext rfl fun r r' hr ↦ ?_)
          subst hr
          exact Subtype.heq_iff_coe_eq (fun _ ↦ by
            rw [show (⟨fun u ↦ (f u).1.numNodes, _⟩ : ↥S).1 r = d r from (f r).2]) |>.mpr rfl }
    have hsumS :
        (∑ d : ↥S,
          (∏ i : Fin t, if (i : ℕ) < m then (MvPolynomial.X i : MvPolynomial (Fin t) R) else 1) *
            ∏ r : Fin m, coeff (d.1 r) (tAryTreeEdgeSeries t R)) =
        ∑ d ∈ S,
          (∏ i : Fin t, if (i : ℕ) < m then (MvPolynomial.X i : MvPolynomial (Fin t) R) else 1) *
            ∏ r : Fin m, coeff (d r) (tAryTreeEdgeSeries t R) :=
      Finset.sum_coe_sort S
        (fun d : Fin m → ℕ ↦
          (∏ i : Fin t, if (i : ℕ) < m then (MvPolynomial.X i : MvPolynomial (Fin t) R) else 1) *
            ∏ r : Fin m, coeff (d r) (tAryTreeEdgeSeries t R))
    rw [Fintype.sum_equiv eSeq
        (fun s ↦ ∏ i : Fin t, (MvPolynomial.X i : MvPolynomial (Fin t) R) ^ (s.1.edgeCount i))
        (fun x ↦ ∏ i : Fin t,
          (MvPolynomial.X i : MvPolynomial (Fin t) R) ^ ((eSeq.symm x).1.edgeCount i))
        (fun (s : { s : GiantRootSequence t m // s.numNodes = k + 1 }) ↦ by simp),
      Fintype.sum_sigma (ι := ↥S)
        (α := fun d : ↥S ↦ ∀ r : Fin m, { tr : TAryTree t // tr.numNodes = d.1 r }),
      ← hsumS]
    congr 2
    refine Finset.sum_congr (M := MvPolynomial (Fin t) R)
      (rfl : (Finset.univ : Finset ↥S) = Finset.univ) fun d _ ↦ ?_
    have hpos : ∀ r : Fin m, 0 < d.1 r := fun r ↦
      (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp d.2).1 r)).1
    simp_rw [fun r ↦ coeff_tAryTreeEdgeSeries_of_pos t R (hpos r)]
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [eSeq, Equiv.coe_fn_symm_mk, GiantRootSequence.edgeCount_def, tAryTreeWeight_def,
      pow_add]
    rw [Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    · rw [Finset.prod_comm (f := fun (r : Fin m) (i : Fin t) ↦
        (MvPolynomial.X i : MvPolynomial (Fin t) R) ^ (f r).1.edgeCount i)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact (Finset.prod_pow_eq_pow_sum (s := Finset.univ)
        (f := fun r ↦ (f r).1.edgeCount i) (MvPolynomial.X i : MvPolynomial (Fin t) R)).symm

/-- **Exact Section 3 Lagrange inversion enumeration formula (division-free integer form)**
(`main.tex` line 130):
for $1 \le m < t$, $m \le n$, and any edge-count vector $a : \mathrm{Fin}\,t \to \mathbb{N}$ with
$1 \le a_i$ for $0 \le i < m$ and $\sum_{i=0}^{t-1} a_i = n$,
\[
  n \cdot \#\{S : \mathrm{GiantRootSequence}\,t\,m \mid |V_{\mathrm{int}}(S)| = n \wedge
    \mathrm{edgeCounts}(S) = a\}
  = m \cdot \Bigl(\prod_{i < m} \binom{n}{a_i - 1}\Bigr)
    \cdot \Bigl(\prod_{i \ge m} \binom{n}{a_i}\Bigr).
\] -/
theorem mul_card_giantRootSequence_edgeProfile {t m n : ℕ} (hm1 : 1 ≤ m) (hmt : m < t)
    (hmn : m ≤ n) (a : Fin t → ℕ) (ha_pos : ∀ i : Fin t, (i : ℕ) < m → 1 ≤ a i)
    (ha_sum : ∑ i : Fin t, a i = n) :
    n * Fintype.card { s : GiantRootSequence t m // s.numNodes = n ∧ s.edgeCounts = a } =
      m * ∏ i : Fin t, n.choose (if (i : ℕ) < m then a i - 1 else a i) := by
  let b : Fin t → ℕ := fun i ↦ if (i : ℕ) < m then a i - 1 else a i
  have hb_sum : ∑ i : Fin t, b i = n - m := by
    have hsplit : ∑ i : Fin t, (a i - if (i : ℕ) < m then 1 else 0) =
        (∑ i : Fin t, a i) - ∑ i : Fin t, if (i : ℕ) < m then 1 else 0 := by
      suffices (∑ i : Fin t, a i) =
          (∑ i : Fin t, (a i - if (i : ℕ) < m then 1 else 0)) +
            ∑ i : Fin t, if (i : ℕ) < m then 1 else 0 by omega
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases him : (i : ℕ) < m
      · have h1 := ha_pos i him
        simp [him, Nat.sub_add_cancel h1]
      · simp [him]
    have hroot : (∑ i : Fin t, if (i : ℕ) < m then 1 else 0) = m := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < m then 1 else 0), ← Finset.sum_filter,
        Finset.sum_const, smul_eq_mul, mul_one,
        show (Finset.range t).filter (· < m) = Finset.range m from by
          ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega,
        Finset.card_range]
    have hb_eq : ∑ i : Fin t, b i = ∑ i : Fin t, (a i - if (i : ℕ) < m then 1 else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases him : (i : ℕ) < m <;> simp [b, him]
    rw [hb_eq, hsplit, ha_sum, hroot]
  rw [Fintype.card_congr (GiantRootSequence.equivTupleShifted n a ha_pos)]
  exact mul_fintypeCard_tuple_edgeCounts_eq hm1 hmn b hb_sum

/-- **Exact integer-division formula for giant-root ordered sequences** (`main.tex` line 130):
for $1 \le m < t$, $m \le n$, $1 \le a_i$ ($i < m$), and $\sum_{i=0}^{t-1} a_i = n$,
\[
  \#\{S : \mathrm{GiantRootSequence}\,t\,m \mid |V_{\mathrm{int}}(S)| = n \wedge
    \mathrm{edgeCounts}(S) = a\}
  = \frac{m \cdot \prod_{i < m} \binom{n}{a_i - 1} \cdot \prod_{i \ge m} \binom{n}{a_i}}{n}.
\] -/
theorem card_giantRootSequence_edgeProfile_eq_div {t m n : ℕ} (hm1 : 1 ≤ m) (hmt : m < t)
    (hmn : m ≤ n) (a : Fin t → ℕ) (ha_pos : ∀ i : Fin t, (i : ℕ) < m → 1 ≤ a i)
    (ha_sum : ∑ i : Fin t, a i = n) :
    Fintype.card { s : GiantRootSequence t m // s.numNodes = n ∧ s.edgeCounts = a } =
      (m * ∏ i : Fin t, n.choose (if (i : ℕ) < m then a i - 1 else a i)) / n := by
  have h := mul_card_giantRootSequence_edgeProfile hm1 hmt hmn a ha_pos ha_sum
  rw [← h, Nat.mul_div_cancel_left _ (by omega)]

/-- **Rational-algebra form of Section 3 (`main.tex` line 130):**
over any commutative $\mathbb{Q}$-algebra $R$, the cardinality of giant-root sequences of $m$
nonempty $t$-ary trees with $n$ nodes and edge-type counts $a_0, \dots, a_{t-1}$ equals
$\frac{m}{n} \prod_{i < m} \binom{n}{a_i - 1} \prod_{i \ge m} \binom{n}{a_i}$. -/
theorem cast_card_giantRootSequence_edgeProfile_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {t m n : ℕ} (hm1 : 1 ≤ m) (hmt : m < t) (hmn : m ≤ n)
    (a : Fin t → ℕ) (ha_pos : ∀ i : Fin t, (i : ℕ) < m → 1 ≤ a i)
    (ha_sum : ∑ i : Fin t, a i = n) :
    (Fintype.card { s : GiantRootSequence t m // s.numNodes = n ∧ s.edgeCounts = a } : R) =
      algebraMap ℚ R ((m : ℚ) / (n : ℚ)) *
        ((∏ i : Fin t, n.choose (if (i : ℕ) < m then a i - 1 else a i) : ℕ) : R) := by
  have hnR : ((n : ℕ) : R) = algebraMap ℚ R (n : ℚ) := by simp
  have hmul : ((n : ℕ) : R) *
      (Fintype.card { s : GiantRootSequence t m // s.numNodes = n ∧ s.edgeCounts = a } : R) =
      algebraMap ℚ R (m : ℚ) *
        ((∏ i : Fin t, n.choose (if (i : ℕ) < m then a i - 1 else a i) : ℕ) : R) := by
    have hnat := mul_card_giantRootSequence_edgeProfile hm1 hmt hmn a ha_pos ha_sum
    have hZ := congrArg (Nat.cast (R := R)) hnat
    simpa only [Nat.cast_mul, map_natCast] using hZ
  have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : ((m : ℚ) / (n : ℚ)) = (1 / (n : ℚ)) * (m : ℚ) := by ring
  calc
    (Fintype.card { s : GiantRootSequence t m // s.numNodes = n ∧ s.edgeCounts = a } : R)
      = algebraMap ℚ R (1 / (n : ℚ)) * (((n : ℕ) : R) *
          (Fintype.card { s : GiantRootSequence t m // s.numNodes = n ∧ s.edgeCounts = a } :
            R)) := by
        rw [← mul_assoc, hnR, ← map_mul, one_div_mul_cancel hne, map_one, one_mul]
    _ = algebraMap ℚ R ((m : ℚ) / (n : ℚ)) *
          ((∏ i : Fin t, n.choose (if (i : ℕ) < m then a i - 1 else a i) : ℕ) : R) := by
        rw [hmul, hdiv, map_mul, mul_assoc]

/-- Boundary case for Section 3: if `a i = 0` for some giant-root edge label `i < m`, no
giant-root ordered sequence can have edge profile `a`. -/
theorem card_giantRootSequence_edgeProfile_eq_zero_of_lt {t m n : ℕ} (a : Fin t → ℕ)
    (ha0 : ∃ i : Fin t, (i : ℕ) < m ∧ a i = 0) :
    Fintype.card { s : GiantRootSequence t m // s.numNodes = n ∧ s.edgeCounts = a } = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun x ↦ ?_⟩
  rcases ha0 with ⟨i, him, hai⟩
  have h1 := x.1.one_le_edgeCount_of_lt him
  have heq : x.1.edgeCount i = a i := congrFun x.2.2 i
  omega

/-- Multivariate coefficient extraction on `giantRootSequenceSeries t m R` over any commutative
$\mathbb{Q}$-algebra $R$: for $1 \le m < t$, $m \le n$, $1 \le a_i$ ($i < m$), and
$\sum_{i=0}^{t-1} a_i = n$,
$[X^n y_0^{a_0} \cdots y_{t-1}^{a_{t-1}}] (y_0 \cdots y_{m-1} G^m) =
\frac{m}{n} \prod_{i < m} \binom{n}{a_i - 1} \prod_{i \ge m} \binom{n}{a_i}$. -/
theorem mvCoeff_coeff_giantRootSequenceSeries_eq_div {R : Type*} [CommRing R] [Algebra ℚ R]
    {t m n : ℕ} (hm1 : 1 ≤ m) (hmt : m < t) (hmn : m ≤ n)
    (a : Fin t → ℕ) (ha_pos : ∀ i : Fin t, (i : ℕ) < m → 1 ≤ a i)
    (ha_sum : ∑ i : Fin t, a i = n) :
    (coeff n (giantRootSequenceSeries t m R)).coeff (Finsupp.equivFunOnFinite.symm a) =
      algebraMap ℚ R ((m : ℚ) / (n : ℚ)) *
        ((∏ i : Fin t, n.choose (if (i : ℕ) < m then a i - 1 else a i) : ℕ) : R) := by
  have hn0 : n ≠ 0 := by omega
  rw [giantRootSequenceSeries_def]
  simp only [coeff_mk, hn0, ↓reduceIte, MvPolynomial.coeff_sum]
  have hterm : ∀ s : { s : GiantRootSequence t m // s.numNodes = n },
      (∏ i : Fin t, (MvPolynomial.X i : MvPolynomial (Fin t) R) ^ (s.1.edgeCount i)).coeff
          (Finsupp.equivFunOnFinite.symm a) =
        if s.1.edgeCounts = a then (1 : R) else 0 := by
    intro s
    have hmon :
        (∏ i : Fin t, (MvPolynomial.X i : MvPolynomial (Fin t) R) ^ (s.1.edgeCount i)) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm s.1.edgeCounts) (1 : R) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul]
      simp [Finsupp.prod_fintype, GiantRootSequence.edgeCounts_apply]
    rw [hmon, MvPolynomial.coeff_monomial]
    by_cases ha : s.1.edgeCounts = a
    · have heq : Finsupp.equivFunOnFinite.symm s.1.edgeCounts =
          Finsupp.equivFunOnFinite.symm a := by rw [ha]
      rw [ite_eq_left heq, ite_eq_left ha]
    · have heq : Finsupp.equivFunOnFinite.symm s.1.edgeCounts ≠
          Finsupp.equivFunOnFinite.symm a :=
        fun h ↦ ha (Finsupp.equivFunOnFinite.symm.injective h)
      rw [ite_eq_right heq, ite_eq_right ha]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  let e : { x : { s : GiantRootSequence t m // s.numNodes = n } // x.1.edgeCounts = a } ≃
      { s : GiantRootSequence t m // s.numNodes = n ∧ s.edgeCounts = a } :=
    { toFun x := ⟨x.1.1, x.1.2, x.2⟩
      invFun y := ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have hcard :
      (#(Finset.univ.filter fun s : { s : GiantRootSequence t m // s.numNodes = n } ↦
          s.1.edgeCounts = a) : R) =
        (Fintype.card { s : GiantRootSequence t m // s.numNodes = n ∧ s.edgeCounts = a } : R) := by
    rw [← Fintype.card_subtype, Fintype.card_congr e]
  rw [hcard]
  exact cast_card_giantRootSequence_edgeProfile_eq hm1 hmt hmn a ha_pos ha_sum

/-- Non-vacuity witness for Section 3: for `t = 3`, `m = 2`, `n = 3`, and edge profile
`a = ![1, 2, 0]`, there are `(2 * (3.choose 0 * 3.choose 1 * 3.choose 0)) / 3 = 2` giant-root
sequences of `2` nonempty ternary trees with `3` internal nodes. -/
theorem giantRootSequence_ternary_witness :
    Fintype.card { s : GiantRootSequence 3 2 // s.numNodes = 3 ∧ s.edgeCounts = ![1, 2, 0] } =
      2 := by
  rw [card_giantRootSequence_edgeProfile_eq_div (by omega) (by omega) (by omega)
    (![1, 2, 0] : Fin 3 → ℕ)
    (fun i hi ↦ by fin_cases i <;> simp at hi ⊢)
    (by simp [Fin.sum_univ_three])]
  norm_num [Fin.prod_univ_three]

end Enumeration

end Papers.arxiv_2205_13374
