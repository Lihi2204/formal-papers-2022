module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gypsy Akhyar, Yifan Guo, Lihexuan Yuan,
   "From boxes to polynomials: a story of generalisation", arXiv:2203.00223,
   https://arxiv.org/abs/2203.00223. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.Specialization
public import PaperLib.Analysis.MacdonaldPolynomialsAt.TwoVariable
public import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.Basis
public import PaperLib.Combinatorics.SymmetricFunction.Jack.JackEvaluation
public import Papers.arxiv_2203_00223.EllipticVersion

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Macdonald Polynomials, Principal Specializations, and the Specialization Square (Section 4)

This module formalizes Section 4 (*The last upgrade: an introduction to Macdonald polynomials*) of
Akhyar, Guo, and Yuan (*From Boxes to Polynomials: A story of generalisation*, `arXiv:2203.00223`):

1. **Elementary symmetric example (L1526)**: explicit formula and permutation invariance of
   $e_2(x_1, x_2, x_3) = x_1 x_2 + x_1 x_3 + x_2 x_3$.
2. **Principal specialization of Schur polynomials and the integer limit (L1538–1542)**:
   bridging `TauCeti.diagramSchurPoly` at `(1, t, ..., t^{n-1})` with `polynomialVersionI` and
   at `1` with `TauCeti.BoundedSSYT` and `integerVersion`.
3. **Principal specialization of Macdonald polynomials and the elliptic version
   (, L1530–1536)**: matching `TauCeti.macdonaldPolyFinTwo q t a b` at
   `(1, t)` with $t^{b(\lambda)}$ times both sides of `ellipticVersion`, and handling arbitrary `n`
   at the minimal column shape `TauCeti.Nat.Partition.ones k`.
4. **The Principal Specialization Square (, L1579–1656)**:
   - `t = 1` edge $\to$ monomial symmetric polynomials $m_\lambda$;
   - `q = t` diagonal $\to$ Schur polynomials $s_\lambda$;
   - `q = 0` edge $\to$ Hall--Littlewood polynomials `TauCeti.hallLittlewoodP` (including an
     explicit identification in `Fin 2` and endpoints $t = 0, 1$);
   - `t = 0` edge $\to$ $q$-Whittaker polynomials $P_\lambda(q, 0)$;
   - `q → 1` (`t ≠ 1`) edge $\to$ elementary symmetric polynomials $e_{\lambda'}$;
   - `q = t^α, t → 1` (`α > 0`, `θ = α⁻¹`) corner limit $\to$ Jack polynomials
     `TauCeti.jackPolyPart`.

## Source correspondence

Source file: `AkhyarGuoYuan.tex` (`arXiv:2203.00223`):
- Section 4, L1526: `esymm_fin_three_two`.
- Section 4, L1538–1542: `schur_principal_cross_mul`, `schur_principal_eq_mul_polynomialVersion`,
  `schur_eval_one_eq_integerVersion`.
- Section 4, L1530–1536 & : `macdonald_fin_two_principal_eq_elliptic`,
  `macdonald_ones_principal_eq_elliptic`.
- Section 4, L1579–1656 & : `macdonald_monomial_specialization`,
  `macdonald_schur_specialization`, `hallLittlewoodP_twoPartPartition`,
  `macdonald_hallLittlewood_specialization`, `macdonald_qWhittaker_specialization`,
  `twoPartPartition_conjugate_parts`, `tendsto_macdonaldCoeffFinTwo_elementary`,
  `tendsto_coeff_macdonaldPolyFinTwo_elementary`, `tendsto_eval_macdonaldPolyFinTwo_elementary`,
  `tendsto_elliptic_jack_principal`, `tendsto_macdonald_fin_two_jack_principal`.
- Non-vacuity witnesses: `macdonaldSquare_two_zero_witness`,
  `macdonaldSquare_fiveFourFourThreeTwo_schur_witness`.
-/

public section

namespace Papers.arxiv_2203_00223

open Finset MvPolynomial

/-! ### Elementary Symmetric Example and Conjugate Two-Part Shapes -/

section ElementarySymmetric

/-- Explicit expansion and symmetry of $e_2(x_0, x_1, x_2) = x_0 x_1 + x_0 x_2 + x_1 x_2$
(Section 4, L1526). -/
theorem esymm_fin_three_two {R : Type*} [CommSemiring R] :
    MvPolynomial.esymm (Fin 3) R 2 = X 0 * X 1 + X 0 * X 2 + X 1 * X 2 ∧
      (MvPolynomial.esymm (Fin 3) R 2).IsSymmetric := by
  refine ⟨?_, MvPolynomial.esymm_isSymmetric (Fin 3) R 2⟩
  rw [MvPolynomial.esymm_eq_sum_subtype]
  have huniv : (Finset.univ : Finset {s : Finset (Fin 3) // s.card = 2}) =
      {⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{1, 2}, by decide⟩} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hp01 : (∏ i ∈ ({0, 1} : Finset (Fin 3)), (X i : MvPolynomial (Fin 3) R)) = X 0 * X 1 := by
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
  have hp02 : (∏ i ∈ ({0, 2} : Finset (Fin 3)), (X i : MvPolynomial (Fin 3) R)) = X 0 * X 2 := by
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
  have hp12 : (∏ i ∈ ({1, 2} : Finset (Fin 3)), (X i : MvPolynomial (Fin 3) R)) = X 1 * X 2 := by
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
  dsimp only
  rw [hp01, hp02, hp12, add_assoc]

private theorem esymm_fin_two_one {R : Type*} [CommSemiring R] :
    MvPolynomial.esymm (Fin 2) R 1 = X 0 + X 1 := by
  rw [MvPolynomial.esymm_one, Fin.sum_univ_two]

private theorem esymm_fin_two_two {R : Type*} [CommSemiring R] :
    MvPolynomial.esymm (Fin 2) R 2 = X 0 * X 1 := by
  rw [MvPolynomial.esymm_eq_sum_subtype]
  have huniv : (Finset.univ : Finset {s : Finset (Fin 2) // s.card = 2}) =
      {⟨Finset.univ, by decide⟩} := by decide
  rw [huniv, Finset.sum_singleton]
  dsimp only
  rw [Fin.prod_univ_two]

/-- The conjugate of `twoPartPartition a b hab` consists of `b` parts of size `2` and `a - b`
parts of size `1`. -/
theorem twoPartPartition_conjugate_parts {a b : ℕ} (hab : b ≤ a) :
    (TauCeti.twoPartPartition a b hab).conjugate.parts =
      Multiset.replicate b 2 + Multiset.replicate (a - b) 1 := by
  let w : List ℕ := List.replicate b 2 ++ List.replicate (a - b) 1
  have hw : w.SortedGE := by
    rw [List.sortedGE_iff_pairwise]
    refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
    · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · intro x hx y hy
      rw [List.mem_replicate] at hx hy
      rw [hx.2, hy.2]
      decide
  have hpos : ∀ x ∈ w, 0 < x := by
    intro x hx
    simp only [w, List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have htrans : (YoungDiagram.ofPartition (TauCeti.twoPartPartition a b hab)).transpose =
      YoungDiagram.ofRowLens w hw := by
    ext ⟨r, c⟩
    simp only [YoungDiagram.mem_cells]
    rw [YoungDiagram.mem_transpose, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_ofRowLens]
    have hlen : w.length = a := by
      simp only [w, List.length_append, List.length_replicate]
      omega
    constructor
    · intro hcr
      have hrc : r < a := by
        have hanti :
            (YoungDiagram.ofPartition (TauCeti.twoPartPartition a b hab)).rowLen c ≤ a := by
          simpa using (YoungDiagram.ofPartition (TauCeti.twoPartPartition a b hab)).rowLen_anti
            0 c (Nat.zero_le c)
        exact hcr.trans_le hanti
      refine ⟨hlen.symm ▸ hrc, ?_⟩
      by_cases hrb : r < b
      · have hidx : r < (List.replicate b 2).length := by simpa using hrb
        rw [List.getElem_append_left hidx, List.getElem_replicate]
        rcases c with _ | _ | c
        · dsimp; omega
        · dsimp; omega
        · simp at hcr
      · have hge : (List.replicate b 2).length ≤ r := by simpa using Nat.le_of_not_lt hrb
        rw [List.getElem_append_right hge, List.getElem_replicate]
        rcases c with _ | c
        · dsimp; omega
        · have hrow1 :
              (YoungDiagram.ofPartition (TauCeti.twoPartPartition a b hab)).rowLen (c + 1) ≤ b := by
            have hanti :=
              (YoungDiagram.ofPartition (TauCeti.twoPartPartition a b hab)).rowLen_anti
                1 (c + 1) (by omega)
            simpa using hanti
          exact absurd (hcr.trans_le hrow1) hrb
    · rintro ⟨hrw, hc⟩
      have hrc : r < a := hlen ▸ hrw
      by_cases hrb : r < b
      · have hidx : r < (List.replicate b 2).length := by simpa using hrb
        rw [List.getElem_append_left hidx, List.getElem_replicate] at hc
        rcases c with _ | _ | c
        · simpa using hrc
        · simpa using hrb
        · omega
      · have hge : (List.replicate b 2).length ≤ r := by simpa using Nat.le_of_not_lt hrb
        rw [List.getElem_append_right hge, List.getElem_replicate] at hc
        rcases c with _ | c
        · simpa using hrc
        · omega
  rw [Nat.Partition.conjugate_parts, htrans, YoungDiagram.rowLens_ofRowLens_eq_self hpos]
  dsimp only [w]
  rw [← Multiset.coe_add, ← Multiset.coe_replicate, ← Multiset.coe_replicate]

/-- For any two-row partition `(a, b)`, the conjugate elementary symmetric polynomial $e_{(a,b)'}$
in two variables equals $(X_0 X_1)^b (X_0 + X_1)^{a - b}$. -/
theorem prod_conjugate_parts_esymm_twoPartPartition {R : Type*} [CommSemiring R] {a b : ℕ}
    (hab : b ≤ a) :
    ((TauCeti.twoPartPartition a b hab).conjugate.parts.map
        (MvPolynomial.esymm (Fin 2) R)).prod =
      (X 0 * X 1) ^ b * (X 0 + X 1) ^ (a - b) := by
  rw [twoPartPartition_conjugate_parts hab, Multiset.map_add, Multiset.prod_add,
    Multiset.map_replicate, Multiset.map_replicate, Multiset.prod_replicate,
    Multiset.prod_replicate, esymm_fin_two_two, esymm_fin_two_one]

end ElementarySymmetric

/-! ### Principal Specialization of Schur Functions and Integer Bridge -/

section SchurPrincipal

/-- **Principal specialization of Schur polynomials (cross-multiplied form, L1538–1542)** over any
commutative ring `R`: connects `TauCeti.diagramSchurPoly` at `(1, t, ..., t^{n-1})` with
`polynomialVersion_cross_mul`. -/
theorem schur_principal_cross_mul {R : Type*} [CommRing R] {μ : YoungDiagram} {n : ℕ}
    (hμ : μ.colLen 0 ≤ n) (t : R) :
    MvPolynomial.eval (fun k : Fin n ↦ t ^ (k : ℕ)) (TauCeti.diagramSchurPoly n R μ) *
        (∏ b ∈ μ.cells, (1 - t ^ μ.hookLength b)) =
      t ^ μ.rowWeight * ∏ b ∈ μ.cells, (1 - t ^ (n + b.2 - b.1)) ∧
    (MvPolynomial.eval (fun k : Fin n ↦ t ^ (k : ℕ)) (TauCeti.diagramSchurPoly n R μ) *
        (∏ b ∈ μ.cells, (1 - t ^ μ.hookLength b))) *
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n, (1 - t ^ (j - i))) =
      t ^ μ.rowWeight * ((∏ b ∈ μ.cells, (1 - t ^ μ.hookLength b)) *
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
          (1 - t ^ (μ.rowLen i - μ.rowLen j + (j - i))))) := by
  have hS := TauCeti.eval_pow_diagramSchurPoly_mul_prod_one_sub_pow_hookLength (R := R) hμ t
  refine ⟨hS, ?_⟩
  rw [hS, mul_assoc, polynomialVersion_cross_mul hμ t]

/-- **Principal specialization of Schur polynomials (field quotient form, L1538–1542)**:
$s_\mu(1, t, \dots, t^{n-1}) = t^{b(\mu)} \prod_{b \in \mu} \frac{1 - t^{n + c(b)}}{1 - t^{h(b)}} =
t^{b(\mu)} \prod_{0 \le i < j < n} \frac{1 - t^{\mu_i - \mu_j + j - i}}{1 - t^{j - i}}$. -/
theorem schur_principal_eq_mul_polynomialVersion {K : Type*} [Field K] {μ : YoungDiagram} {n : ℕ}
    (hμ : μ.colLen 0 ≤ n) {t : K} (hhook : ∀ b ∈ μ.cells, 1 - t ^ μ.hookLength b ≠ 0)
    (hdiff : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.Ico (i + 1) n, 1 - t ^ (j - i) ≠ 0) :
    MvPolynomial.eval (fun k : Fin n ↦ t ^ (k : ℕ)) (TauCeti.diagramSchurPoly n K μ) =
      t ^ μ.rowWeight *
        (∏ b ∈ μ.cells, ((1 - t ^ (n + b.2 - b.1)) / (1 - t ^ μ.hookLength b))) ∧
    MvPolynomial.eval (fun k : Fin n ↦ t ^ (k : ℕ)) (TauCeti.diagramSchurPoly n K μ) =
      t ^ μ.rowWeight *
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
          ((1 - t ^ (μ.rowLen i - μ.rowLen j + (j - i))) / (1 - t ^ (j - i)))) := by
  have hS := TauCeti.eval_pow_diagramSchurPoly_eq_mul_prod_one_sub_pow_div hμ hhook
  refine ⟨hS, ?_⟩
  rw [hS, polynomialVersionI hμ hhook hdiff]

/-- **Integer limit `t = 1` of the Schur principal specialization**: over a characteristic-zero
field `K`, $s_\mu(1, \dots, 1) = |\mathrm{SSYT}_n(\mu)|$ agrees with both sides of
`integerVersion`. -/
theorem schur_eval_one_eq_integerVersion {K : Type*} [Field K] [CharZero K] {μ : YoungDiagram}
    {n : ℕ} (hμ : μ.colLen 0 ≤ n) :
    MvPolynomial.eval 1 (TauCeti.diagramSchurPoly n K μ) =
      (Nat.card (TauCeti.BoundedSSYT n μ) : K) ∧
    MvPolynomial.eval 1 (TauCeti.diagramSchurPoly n K μ) =
      ∏ b ∈ μ.cells, (((n : K) + YoungDiagram.cellContent b) / (μ.hookLength b : K)) ∧
    MvPolynomial.eval 1 (TauCeti.diagramSchurPoly n K μ) =
      ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        (((μ.rowLen i : K) - μ.rowLen j + j - i) / ((j : K) - i)) := by
  have hev := TauCeti.eval_one_diagramSchurPoly_eq_prod_div (K := K) hμ
  have hLHS : (∏ b ∈ μ.cells, (((n : K) + b.2 - b.1) / μ.hookLength b)) =
      ∏ b ∈ μ.cells, (((n : K) + YoungDiagram.cellContent b) / (μ.hookLength b : K)) := by
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [YoungDiagram.cellContent_def]
    push_cast
    ring_nf
  have hA : MvPolynomial.eval 1 (TauCeti.diagramSchurPoly n K μ) =
      ∏ b ∈ μ.cells, (((n : K) + YoungDiagram.cellContent b) / (μ.hookLength b : K)) :=
    hev.trans hLHS
  have hssyt : (Nat.card (TauCeti.BoundedSSYT n μ) : K) =
      MvPolynomial.eval 1 (TauCeti.diagramSchurPoly n K μ) := by
    have hnat := congrArg (Nat.cast : ℕ → K) (TauCeti.card_boundedSSYT_mul_prod_hookLength hμ)
    push_cast at hnat
    have hhook_ne : (∏ b ∈ μ.cells, (μ.hookLength b : K)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b _ ↦ Nat.cast_ne_zero.mpr (μ.hookLength_pos b).ne'
    have hnum : (∏ b ∈ μ.cells, ((n + b.2 - b.1 : ℕ) : K)) =
        ∏ b ∈ μ.cells, ((n : K) + b.2 - b.1) := by
      refine Finset.prod_congr rfl fun b hb ↦ ?_
      have hblt : b.1 < n :=
        (YoungDiagram.lt_colLen_zero_of_mem ((YoungDiagram.mem_cells _).mp hb)).trans_le hμ
      rw [Nat.cast_sub (by omega), Nat.cast_add]
    rw [hev, Finset.prod_div_distrib, eq_div_iff hhook_ne, ← hnum, hnat]
  refine ⟨hssyt.symm, hA, hA.trans (integerVersion hμ)⟩

end SchurPrincipal

/-! ### Macdonald Principal Specialization and the Elliptic Version (`fig:square3levels`) -/

section MacdonaldPrincipal

/-- The row weight $b(\mu) = \sum_i i \mu_i$ of a two-row diagram `(a, b)` equals `b`. -/
theorem rowWeight_ofPartition_twoPartPartition {a b : ℕ} (hab : b ≤ a) :
    (YoungDiagram.ofPartition (TauCeti.twoPartPartition a b hab)).rowWeight = b := by
  let μ := YoungDiagram.ofPartition (TauCeti.twoPartPartition a b hab)
  have hcol : μ.colLen 0 ≤ 2 :=
    (YoungDiagram.colLen_zero_ofPartition _).trans_le
      (TauCeti.card_parts_twoPartPartition_le a b hab)
  rw [YoungDiagram.rowWeight_eq_sum_mul_rowLen hcol, Finset.sum_range_succ, Finset.sum_range_one]
  simp [μ]

/-- **Two-variable Macdonald principal specialization and Elliptic version (`fig:square3levels`,
L1530–1536)**: evaluating `TauCeti.macdonaldPolyFinTwo q t a b` at `(1, t)` equals
$t^{b(\mu)}$ times both the right-hand side and the left-hand side of `ellipticVersion` for
`μ = ofPartition (twoPartPartition a b hab)` and `n = 2`. -/
theorem macdonald_fin_two_principal_eq_elliptic {K : Type*} [Field K] {q t : K} {a b : ℕ}
    (hab : b ≤ a) (hq : ∀ m : ℕ, 1 ≤ m → 1 - q ^ m ≠ 0)
    (ht : ∀ r : ℕ, 1 ≤ r → r ≤ a - b - 1 →
      TauCeti.qPochhammer (q ^ (a - b - r) * t) q r ≠ 0)
    (htd : TauCeti.qPochhammer t q (a - b) ≠ 0)
    (hhook : ∀ c ∈ (YoungDiagram.ofPartition (TauCeti.twoPartPartition a b hab)).cells,
      1 - q ^ (YoungDiagram.ofPartition (TauCeti.twoPartPartition a b hab)).armLength c *
        t ^ ((YoungDiagram.ofPartition (TauCeti.twoPartPartition a b hab)).legLength c + 1) ≠ 0) :
    let μ := YoungDiagram.ofPartition (TauCeti.twoPartPartition a b hab)
    MvPolynomial.eval (fun k : Fin 2 ↦ t ^ (k : ℕ)) (TauCeti.macdonaldPolyFinTwo q t a b) =
        t ^ μ.rowWeight *
          (∏ i ∈ Finset.range 2, ∏ j ∈ Finset.Ico (i + 1) 2,
            ∏ r ∈ Finset.range (μ.rowLen i - μ.rowLen j),
              ((1 - q ^ r * t ^ (j - i + 1)) / (1 - q ^ r * t ^ (j - i)))) ∧
      MvPolynomial.eval (fun k : Fin 2 ↦ t ^ (k : ℕ)) (TauCeti.macdonaldPolyFinTwo q t a b) =
        t ^ μ.rowWeight *
          (∏ c ∈ μ.cells,
            ((1 - q ^ μ.coarmLength c * t ^ (2 - μ.colegLength c)) /
              (1 - q ^ μ.armLength c * t ^ (μ.legLength c + 1)))) := by
  intro μ
  have hfun : (fun k : Fin 2 ↦ t ^ (k : ℕ)) = ![1, t] := by
    ext k
    fin_cases k <;> simp
  have hcol : μ.colLen 0 ≤ 2 :=
    (YoungDiagram.colLen_zero_ofPartition _).trans_le
      (TauCeti.card_parts_twoPartPartition_le a b hab)
  have hR_prod : (∏ i ∈ Finset.range 2, ∏ j ∈ Finset.Ico (i + 1) 2,
      ∏ r ∈ Finset.range (μ.rowLen i - μ.rowLen j),
        ((1 - q ^ r * t ^ (j - i + 1)) / (1 - q ^ r * t ^ (j - i)))) =
      TauCeti.qPochhammer (t ^ 2) q (a - b) / TauCeti.qPochhammer t q (a - b) := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]
    simp only [Nat.reduceAdd, Finset.Ico_self, Finset.prod_empty, mul_one]
    have h0 : Finset.Ico 1 2 = {1} := by decide
    rw [h0, Finset.prod_singleton]
    have hrow0 : μ.rowLen 0 = a := TauCeti.rowLen_ofPartition_twoPartPartition_zero a b hab
    have hrow1 : μ.rowLen 1 = b := TauCeti.rowLen_ofPartition_twoPartPartition_one a b hab
    rw [hrow0, hrow1, Finset.prod_div_distrib, TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
    congr 1 <;> refine Finset.prod_congr rfl fun r _ ↦ ?_ <;> ring
  have hR_eq : MvPolynomial.eval (fun k : Fin 2 ↦ t ^ (k : ℕ))
      (TauCeti.macdonaldPolyFinTwo q t a b) =
      t ^ μ.rowWeight *
        (∏ i ∈ Finset.range 2, ∏ j ∈ Finset.Ico (i + 1) 2,
          ∏ r ∈ Finset.range (μ.rowLen i - μ.rowLen j),
            ((1 - q ^ r * t ^ (j - i + 1)) / (1 - q ^ r * t ^ (j - i)))) := by
    rw [hfun, TauCeti.eval_principal_macdonaldPolyFinTwo hq ht htd, hR_prod,
      rowWeight_ofPartition_twoPartPartition hab]
  have hrhs : ∀ i ∈ Finset.range 2, ∀ j ∈ Finset.Ico (i + 1) 2,
      ∀ r ∈ Finset.range (μ.rowLen i - μ.rowLen j), 1 - q ^ r * t ^ (j - i) ≠ 0 := by
    intro i hi j hj r hr
    have hij : i < j := (Finset.mem_Ico.mp hj).1
    have hjn : j < 2 := (Finset.mem_Ico.mp hj).2
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0; subst hj1
    rw [TauCeti.rowLen_ofPartition_twoPartPartition_zero,
      TauCeti.rowLen_ofPartition_twoPartPartition_one] at hr
    rw [TauCeti.qPochhammer_def] at htd
    have hq_prod := Finset.prod_ne_zero_iff.mp htd r hr
    simpa [pow_one, mul_comm t] using hq_prod
  refine ⟨hR_eq, hR_eq.trans ?_⟩
  rw [ellipticVersion hcol hhook hrhs]

/-- **Arbitrary-`n` Macdonald principal specialization at minimal column shape `(1^k)`**: for
`k ≤ n`, `MvPolynomial.esymm (Fin n) ℂ k` is the unique Macdonald polynomial of shape `ones k` at
all parameters, and over any field `K` its principal specialization matches `t^{binom(k,2)}` times
both sides of `ellipticVersion`. -/
theorem macdonald_ones_principal_eq_elliptic {K : Type*} [Field K] {n k : ℕ} (hk : k ≤ n)
    (q : K) {t : K} (ht : ∀ m ∈ Finset.Icc 1 n, 1 - t ^ m ≠ 0) :
    let μ := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones k)
    (∀ qC tC : ℂ, TauCeti.IsMacdonaldPoly qC tC (TauCeti.Nat.Partition.ones k)
          (MvPolynomial.esymm (Fin n) ℂ k)) ∧
      (∀ {qR tR : ℝ}, |qR| < 1 → |tR| < 1 → ∀ P : MvPolynomial (Fin n) ℂ,
        TauCeti.IsMacdonaldPoly (qR : ℂ) (tR : ℂ) (TauCeti.Nat.Partition.ones k) P ↔
          P = MvPolynomial.esymm (Fin n) ℂ k) ∧
      MvPolynomial.eval (fun i : Fin n ↦ t ^ (i : ℕ)) (MvPolynomial.esymm (Fin n) K k) =
        t ^ μ.rowWeight *
          (∏ c ∈ μ.cells,
            ((1 - q ^ μ.coarmLength c * t ^ (n - μ.colegLength c)) /
              (1 - q ^ μ.armLength c * t ^ (μ.legLength c + 1)))) ∧
      MvPolynomial.eval (fun i : Fin n ↦ t ^ (i : ℕ)) (MvPolynomial.esymm (Fin n) K k) =
        t ^ μ.rowWeight *
          (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
            ∏ r ∈ Finset.range (μ.rowLen i - μ.rowLen j),
              ((1 - q ^ r * t ^ (j - i + 1)) / (1 - q ^ r * t ^ (j - i)))) := by
  intro μ
  have hn : k ≤ Fintype.card (Fin n) := by simpa using hk
  have hM1 : ∀ qC tC : ℂ, TauCeti.IsMacdonaldPoly qC tC (TauCeti.Nat.Partition.ones k)
      (MvPolynomial.esymm (Fin n) ℂ k) := TauCeti.isMacdonaldPoly_ones_esymm hn
  have hM2 : ∀ {qR tR : ℝ}, |qR| < 1 → |tR| < 1 → ∀ P : MvPolynomial (Fin n) ℂ,
      TauCeti.IsMacdonaldPoly (qR : ℂ) (tR : ℂ) (TauCeti.Nat.Partition.ones k) P ↔
        P = MvPolynomial.esymm (Fin n) ℂ k := fun hqR htR _ ↦
    TauCeti.isMacdonaldPoly_ones_ofReal_iff hqR htR hn
  have hμ_col : μ.colLen 0 = k := by
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
      Multiset.card_replicate]
  have hμ_le : μ.colLen 0 ≤ n := hμ_col.trans_le hk
  have hrow_le : μ.rowLen 0 ≤ 1 := YoungDiagram.rowLen_ofPartition_ones_le_one k 0
  have hcells : μ.cells = Finset.range k ×ˢ {0} := by
    rw [YoungDiagram.cells_eq_of_rowLen_le_one hrow_le, hμ_col]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hbot : μ = ⊥ := by
      ext x
      rw [hcells]
      simp
    refine ⟨hM1, hM2, ?_, ?_⟩ <;> simp [hbot]
  · have h1t : 1 - t ≠ 0 := by simpa using ht 1 (Finset.mem_Icc.mpr ⟨le_rfl, hkpos.trans_le hk⟩)
    have hqInt_ne : ∀ m ∈ Finset.range k, QAnalogue.qInt t (m + 1) ≠ 0 := by
      intro m hm
      have hm1 : 1 - t ^ (m + 1) ≠ 0 :=
        ht (m + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos m,
          by have := Finset.mem_range.mp hm; omega⟩)
      intro h0
      have hmul := QAnalogue.one_sub_mul_qInt t (m + 1)
      rw [h0, mul_zero] at hmul
      exact hm1 hmul.symm
    have hhook : ∀ c ∈ μ.cells,
        1 - q ^ μ.armLength c * t ^ (μ.legLength c + 1) ≠ 0 := by
      intro c hc
      have hcmem : c ∈ μ := (YoungDiagram.mem_cells _).mp hc
      have hle : μ.rowLen c.1 ≤ 1 := YoungDiagram.rowLen_ofPartition_ones_le_one k c.1
      have hc2 : c.2 = 0 := by
        have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hcmem
        omega
      have hc1 : c.1 < k := (YoungDiagram.lt_colLen_zero_of_mem hcmem).trans_eq hμ_col
      have harm : μ.armLength c = 0 := by
        rw [YoungDiagram.armLength_def]
        omega
      have hleg : μ.legLength c + 1 = k - c.1 := by
        rw [YoungDiagram.legLength_def, hc2, hμ_col]
        omega
      rw [harm, pow_zero, one_mul, hleg]
      exact ht (k - c.1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hrhs : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.Ico (i + 1) n,
        ∀ r ∈ Finset.range (μ.rowLen i - μ.rowLen j), 1 - q ^ r * t ^ (j - i) ≠ 0 := by
      intro i _ j hj r hr
      have hij : i < j := (Finset.mem_Ico.mp hj).1
      have hjn : j < n := (Finset.mem_Ico.mp hj).2
      have hri : μ.rowLen i ≤ 1 := YoungDiagram.rowLen_ofPartition_ones_le_one k i
      have hr0 : r = 0 := by
        have := Finset.mem_range.mp hr
        omega
      subst hr0
      rw [pow_zero, one_mul]
      exact ht (j - i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hL_eq : MvPolynomial.eval (fun i : Fin n ↦ t ^ (i : ℕ)) (MvPolynomial.esymm (Fin n) K k) =
        t ^ μ.rowWeight *
          (∏ c ∈ μ.cells,
            ((1 - q ^ μ.coarmLength c * t ^ (n - μ.colegLength c)) /
              (1 - q ^ μ.armLength c * t ^ (μ.legLength c + 1)))) := by
      rw [TauCeti.eval_pow_esymm_eq_mul_prod_div hk hqInt_ne,
        ← YoungDiagram.rowWeight_ofPartition_ones k]
      congr 1
      have hdiv_qInt : ∀ m ∈ Finset.range k,
          QAnalogue.qInt t (n - m) / QAnalogue.qInt t (m + 1) =
            (1 - t ^ (n - m)) / (1 - t ^ (m + 1)) := fun m _ ↦ by
        rw [← QAnalogue.one_sub_mul_qInt t (n - m), ← QAnalogue.one_sub_mul_qInt t (m + 1)]
        exact (mul_div_mul_left _ _ h1t).symm
      rw [Finset.prod_congr rfl hdiv_qInt, Finset.prod_div_distrib, hcells, Finset.prod_product]
      simp_rw [Finset.prod_singleton]
      rw [Finset.prod_div_distrib]
      have hnum : (∏ x ∈ Finset.range k,
          (1 - q ^ μ.coarmLength (x, 0) * t ^ (n - μ.colegLength (x, 0)))) =
          ∏ m ∈ Finset.range k, (1 - t ^ (n - m)) := by
        refine Finset.prod_congr rfl fun m hm ↦ ?_
        have hmem : (m, 0) ∈ μ := by
          rw [← YoungDiagram.mem_cells, hcells]
          exact Finset.mem_product.mpr ⟨hm, Finset.mem_singleton_self 0⟩
        rw [YoungDiagram.coarmLength_eq_snd hmem, YoungDiagram.colegLength_eq_fst hmem]
        simp
      have hden : (∏ x ∈ Finset.range k,
          (1 - q ^ μ.armLength (x, 0) * t ^ (μ.legLength (x, 0) + 1))) =
          ∏ m ∈ Finset.range k, (1 - t ^ (m + 1)) := by
        rw [← Finset.prod_range_reflect (fun m ↦ (1 : K) - t ^ (m + 1)) k]
        refine Finset.prod_congr rfl fun m hm ↦ ?_
        have hm' : m < k := Finset.mem_range.mp hm
        have hle : μ.rowLen m ≤ 1 := YoungDiagram.rowLen_ofPartition_ones_le_one k m
        have harm : μ.armLength (m, 0) = 0 := by
          rw [YoungDiagram.armLength_def]
          dsimp only
          omega
        have hleg : μ.legLength (m, 0) + 1 = k - 1 - m + 1 := by
          rw [YoungDiagram.legLength_def, hμ_col]
          dsimp only
          omega
        rw [harm, pow_zero, one_mul, hleg]
      rw [hnum, hden]
    refine ⟨hM1, hM2, hL_eq, hL_eq.trans ?_⟩
    rw [ellipticVersion hμ_le hhook hrhs]

end MacdonaldPrincipal

/-! ### The Principal Specialization Square (`fig:square`, L1579–1656) -/

section SpecializationSquare

/-- **Edge `t = 1` of the Specialization Square (L1581)**: $P_\lambda(q, 1) = m_\lambda$ in two
variables unconditionally, and in `n` variables via `TauCeti.isMacdonaldConstPoly_iff_eq_msymm`. -/
theorem macdonald_monomial_specialization {K : Type*} [Field K] (q : K) {a b : ℕ} (hab : b ≤ a)
    {n m : ℕ} (μ : m.Partition) (hμ : μ.parts.card ≤ n) (P : MvPolynomial (Fin n) ℂ) :
    TauCeti.macdonaldPolyFinTwo q 1 a b =
        MvPolynomial.msymm (Fin 2) K (TauCeti.twoPartPartition a b hab) ∧
      (TauCeti.IsMacdonaldConstPoly μ P ↔ P = MvPolynomial.msymm (Fin n) ℂ μ) :=
  ⟨TauCeti.macdonaldPolyFinTwo_one_right q hab,
    TauCeti.isMacdonaldConstPoly_iff_eq_msymm (by simpa using hμ)⟩

/-- **Diagonal `q = t` of the Specialization Square (L1581, L1540–1542)**: $P_\lambda(q, q) =
s_\lambda$ in two variables under denominator nonvanishing, and uniquely in `n` variables over `ℂ`
for `|q| < 1`. -/
theorem macdonald_schur_specialization {K : Type*} [Field K] {q : K} {a b : ℕ} (hab : b ≤ a)
    (hq : ∀ r : ℕ, 1 ≤ r → r ≤ a - b - 1 →
      TauCeti.qPochhammer q q r * TauCeti.qPochhammer (q ^ (a - b - r + 1)) q r ≠ 0)
    {qR : ℝ} (hqR : |qR| < 1) {n m : ℕ} (μ : m.Partition) (hμ : μ.parts.card ≤ n)
    (P : MvPolynomial (Fin n) ℂ) :
    TauCeti.macdonaldPolyFinTwo q q a b =
        TauCeti.schurPoly (Fin 2) K (TauCeti.twoPartPartition a b hab) ∧
      (TauCeti.IsMacdonaldPoly (qR : ℂ) (qR : ℂ) μ P ↔ P = TauCeti.schurPoly (Fin n) ℂ μ) :=
  ⟨TauCeti.macdonaldPolyFinTwo_self hab hq,
    TauCeti.isMacdonaldPoly_self_ofReal_iff hqR (by simpa using hμ)⟩

private theorem perm_fin_two_eq_or (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap (0 : Fin 2) 1 := by
  revert σ
  decide

private theorem skewSymmetrize_fin_two {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R) :
    TauCeti.skewSymmetrize p = p - MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p := by
  rw [TauCeti.skewSymmetrize_def]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [huniv, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
  have hsgn : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 := Equiv.Perm.sign_swap (by decide)
  simp [hsgn, sub_eq_add_neg]

private theorem hlSymmetrizer_fin_two_affine {R : Type*} [CommRing R] (μ : YoungDiagram) (t : R) :
    TauCeti.hlSymmetrizer R 2 μ t =
      C (1 - t) * TauCeti.hlSymmetrizer R 2 μ 0 + C t * TauCeti.hlSymmetrizer R 2 μ 1 := by
  have hker : TauCeti.hlKernel 2 t =
      C (1 - t) * TauCeti.hlKernel 2 0 + C t * TauCeti.hlKernel 2 1 := by
    rw [TauCeti.hlKernel_def, TauCeti.hlKernel_def, TauCeti.hlKernel_def]
    have h0 : (Finset.Ioi (0 : Fin 2)) = {1} := by decide
    have h1 : (Finset.Ioi (1 : Fin 2)) = ∅ := by decide
    simp only [Fin.prod_univ_two, h0, h1, Finset.prod_singleton, Finset.prod_empty, mul_one,
      map_sub, map_one, map_zero, zero_mul, sub_zero, one_mul]
    ring
  rw [TauCeti.hlSymmetrizer_def, hker, mul_add, TauCeti.skewSymmetrize_add,
    ← mul_assoc, mul_comm _ (C (1 - t)), mul_assoc, TauCeti.skewSymmetrize_C_mul,
    ← mul_assoc (∏ i : Fin 2, X i ^ μ.rowLen i), mul_comm _ (C t), mul_assoc,
    TauCeti.skewSymmetrize_C_mul, TauCeti.hlSymmetrizer_def, TauCeti.hlSymmetrizer_def]

private theorem alternant_fin_two_staircase {R : Type*} [CommRing R] :
    TauCeti.alternant (Fin 2) R (fun j : Fin 2 ↦ 2 - 1 - (j : ℕ)) = X 0 - X 1 := by
  rw [TauCeti.alternant_staircase_eq_prod]
  have h0 : (Finset.Ioi (0 : Fin 2)) = {1} := by decide
  have h1 : (Finset.Ioi (1 : Fin 2)) = ∅ := by decide
  rw [Fin.prod_univ_two, h0, h1, Finset.prod_singleton, Finset.prod_empty, mul_one]

/-- In two variables, the Hall--Littlewood polynomial `TauCeti.hallLittlewoodP R 2 μ t` for any
two-row shape `(a, b)` equals `(1 - t) s_{(a,b)} + t m_{(a,b)}` over any commutative ring `R`. -/
theorem hallLittlewoodP_twoPartPartition {R : Type*} [CommRing R] (t : R) {a b : ℕ} (hab : b ≤ a) :
    TauCeti.hallLittlewoodP R 2 (YoungDiagram.ofPartition (TauCeti.twoPartPartition a b hab)) t =
      C (1 - t) * TauCeti.schurPoly (Fin 2) R (TauCeti.twoPartPartition a b hab) +
        C t * MvPolynomial.msymm (Fin 2) R (TauCeti.twoPartPartition a b hab) := by
  let lam := TauCeti.twoPartPartition a b hab
  let μ := YoungDiagram.ofPartition lam
  have hcol : μ.colLen 0 ≤ 2 :=
    (YoungDiagram.colLen_zero_ofPartition _).trans_le
      (TauCeti.card_parts_twoPartPartition_le a b hab)
  have hvan_ne : (X 0 - X 1 : MvPolynomial (Fin 2) (Polynomial ℤ)) ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval ![1, 0]) h0
    simp at hev
  rcases eq_or_lt_of_le hab with rfl | hba
  · have hmult : TauCeti.hlMultiplicityPoly 2 μ = 1 + Polynomial.X := by
      rw [TauCeti.hlMultiplicityPoly_def, TauCeti.hlMultiplicity_def]
      have hrow0 : μ.rowLen 0 = b := TauCeti.rowLen_ofPartition_twoPartPartition_zero b b le_rfl
      have hrow1 : μ.rowLen 1 = b := TauCeti.rowLen_ofPartition_twoPartPartition_one b b le_rfl
      rw [hrow0]
      have hpart : ∀ k ∈ Finset.range (b + 1),
          QAnalogue.qFactorial (Polynomial.X : Polynomial ℤ) (TauCeti.hlPartMult 2 μ k) =
            if k = b then 1 + Polynomial.X else 1 := by
        intro k _
        rw [TauCeti.hlPartMult_def]
        by_cases hkb : k = b
        · subst hkb
          have hcard : (Finset.univ.filter fun i : Fin 2 ↦ μ.rowLen i = k).card = 2 := by
            rw [show (Finset.univ.filter fun i : Fin 2 ↦ μ.rowLen i = k) = Finset.univ from
              Finset.filter_true_of_mem fun i _ ↦ by fin_cases i <;> simp [hrow0, hrow1]]
            simp
          rw [ite_eq_left rfl, hcard, QAnalogue.qFactorial_succ, QAnalogue.qFactorial_one_right,
            one_mul, QAnalogue.qInt_succ', QAnalogue.qInt_one_right, mul_one]
        · have hcard : (Finset.univ.filter fun i : Fin 2 ↦ μ.rowLen i = k).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _
            fin_cases i <;> simp [hrow0, hrow1, Ne.symm hkb]
          rw [ite_eq_right hkb, hcard, QAnalogue.qFactorial_zero]
      rw [Finset.prod_congr rfl hpart, Finset.prod_ite_eq']
      simp
    have hsymm_eq : TauCeti.hlSymmetrizer (Polynomial ℤ) 2 μ Polynomial.X =
        C (1 + Polynomial.X) * (X 0 - X 1) * (X 0 * X 1) ^ b := by
      have hrow0 : μ.rowLen 0 = b := TauCeti.rowLen_ofPartition_twoPartPartition_zero b b le_rfl
      have hrow1 : μ.rowLen 1 = b := TauCeti.rowLen_ofPartition_twoPartPartition_one b b le_rfl
      rw [TauCeti.hlSymmetrizer_def, Fin.prod_univ_two]
      simp only [Fin.val_zero, Fin.val_one, hrow0, hrow1, ← mul_pow]
      have hprod_symm : ((X 0 * X 1 : MvPolynomial (Fin 2) (Polynomial ℤ)) ^ b).IsSymmetric := by
        intro σ
        rw [map_pow, map_mul]
        rcases perm_fin_two_eq_or σ with rfl | rfl
        · simp
        · simp [mul_comm]
      rw [TauCeti.skewSymmetrize_mul_of_isSymmetric hprod_symm, skewSymmetrize_fin_two,
        TauCeti.hlKernel_def]
      have h0 : (Finset.Ioi (0 : Fin 2)) = {1} := by decide
      have h1 : (Finset.Ioi (1 : Fin 2)) = ∅ := by decide
      rw [Fin.prod_univ_two, h0, h1, Finset.prod_singleton, Finset.prod_empty, mul_one,
        map_sub, map_mul, rename_C, rename_X, rename_X]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, map_add, map_one]
      ring
    have hZ_poly : TauCeti.hallLittlewoodPPoly 2 μ = (X 0 * X 1) ^ b := by
      have hdef := TauCeti.hlMultiplicityPoly_mul_alternant_mul_hallLittlewoodPPoly hcol
      rw [hmult, alternant_fin_two_staircase, hsymm_eq] at hdef
      have hne : (C (1 + Polynomial.X) * (X 0 - X 1) :
          MvPolynomial (Fin 2) (Polynomial ℤ)) ≠ 0 := by
        refine mul_ne_zero (fun hc ↦ ?_) hvan_ne
        have hmon : (Polynomial.X + Polynomial.C (1 : ℤ) : Polynomial ℤ) ≠ 0 :=
          (Polynomial.monic_X_add_C (1 : ℤ)).ne_zero
        have h1x : (1 + Polynomial.X : Polynomial ℤ) = Polynomial.X + Polynomial.C 1 := by
          simp [add_comm]
        exact hmon (h1x ▸ MvPolynomial.C_eq_zero.mp hc)
      exact mul_left_cancel₀ hne hdef
    have hR : ∀ s : R, TauCeti.hallLittlewoodP R 2 μ s = (X 0 * X 1) ^ b := fun s ↦ by
      rw [TauCeti.hallLittlewoodP_def, hZ_poly, map_pow, map_mul, map_X, map_X]
    have hS : TauCeti.schurPoly (Fin 2) R lam = (X 0 * X 1) ^ b := by
      rw [← TauCeti.hallLittlewoodP_eval_zero_ofPartition R 2 lam, hR 0]
    have hM : MvPolynomial.msymm (Fin 2) R lam = (X 0 * X 1) ^ b := by
      rw [← TauCeti.hallLittlewoodP_eval_one R 2 lam, hR 1]
    rw [hR t, hS, hM, ← add_mul, ← map_add, sub_add_cancel, map_one, one_mul]
  · have hmult : ∀ s : Polynomial ℤ, TauCeti.hlMultiplicity (Polynomial ℤ) 2 μ s = 1 := by
      intro s
      rw [TauCeti.hlMultiplicity_def]
      refine Finset.prod_eq_one fun k _ ↦ ?_
      rw [TauCeti.hlPartMult_def]
      have hrow0 : μ.rowLen 0 = a := TauCeti.rowLen_ofPartition_twoPartPartition_zero a b hab
      have hrow1 : μ.rowLen 1 = b := TauCeti.rowLen_ofPartition_twoPartPartition_one a b hab
      have hle1 : (Finset.univ.filter fun i : Fin 2 ↦ μ.rowLen i = k).card ≤ 1 := by
        have hsub : (Finset.univ.filter fun i : Fin 2 ↦ μ.rowLen i = k) ⊆ {0} ∨
            (Finset.univ.filter fun i : Fin 2 ↦ μ.rowLen i = k) ⊆ {1} := by
          by_cases hk0 : a = k
          · left
            intro i hi
            rw [Finset.mem_filter] at hi
            fin_cases i
            · simp
            · dsimp at hi
              rw [hrow1] at hi
              omega
          · right
            intro i hi
            rw [Finset.mem_filter] at hi
            fin_cases i
            · dsimp at hi
              rw [hrow0] at hi
              omega
            · simp
        rcases hsub with hsub | hsub <;> exact (Finset.card_le_card hsub).trans (by simp)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · rw [h0, QAnalogue.qFactorial_zero]
      · rw [h1, QAnalogue.qFactorial_one_right]
    have hZ_poly : TauCeti.hallLittlewoodPPoly 2 μ =
        C (1 - Polynomial.X) * TauCeti.schurPoly (Fin 2) (Polynomial ℤ) lam +
          C Polynomial.X * MvPolynomial.msymm (Fin 2) (Polynomial ℤ) lam := by
      have hX := TauCeti.hlMultiplicity_mul_alternant_mul_hallLittlewoodP (Polynomial ℤ) hcol
        Polynomial.X
      have h0 := TauCeti.hlMultiplicity_mul_alternant_mul_hallLittlewoodP (Polynomial ℤ) hcol 0
      have h1 := TauCeti.hlMultiplicity_mul_alternant_mul_hallLittlewoodP (Polynomial ℤ) hcol 1
      rw [hmult Polynomial.X, map_one, one_mul, TauCeti.hallLittlewoodP_polyX] at hX
      rw [hmult 0, map_one, one_mul, TauCeti.hallLittlewoodP_eval_zero_ofPartition] at h0
      rw [hmult 1, map_one, one_mul, TauCeti.hallLittlewoodP_eval_one] at h1
      have hlin := hlSymmetrizer_fin_two_affine (R := Polynomial ℤ) μ Polynomial.X
      rw [← hX, ← h0, ← h1] at hlin
      have hlin' : TauCeti.alternant (Fin 2) (Polynomial ℤ) (fun j : Fin 2 ↦ 2 - 1 - (j : ℕ)) *
            TauCeti.hallLittlewoodPPoly 2 μ =
          TauCeti.alternant (Fin 2) (Polynomial ℤ) (fun j : Fin 2 ↦ 2 - 1 - (j : ℕ)) *
            (C (1 - Polynomial.X) * TauCeti.schurPoly (Fin 2) (Polynomial ℤ) lam +
              C Polynomial.X * MvPolynomial.msymm (Fin 2) (Polynomial ℤ) lam) := by
        rw [hlin]
        ring
      rw [alternant_fin_two_staircase] at hlin'
      exact mul_left_cancel₀ hvan_ne hlin'
    have hdef_R := congrArg (MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom R) t))
      hZ_poly
    rw [← TauCeti.hallLittlewoodP_def, map_add, map_mul, map_mul, map_C, map_C] at hdef_R
    have hevX : Polynomial.eval₂RingHom (Int.castRingHom R) t Polynomial.X = t :=
      Polynomial.eval₂_X _ _
    have hev1X : Polynomial.eval₂RingHom (Int.castRingHom R) t (1 - Polynomial.X) = 1 - t := by
      rw [map_sub, map_one, hevX]
    rw [hevX, hev1X] at hdef_R
    rw [← TauCeti.hallLittlewoodP_eval_zero_ofPartition (Polynomial ℤ) 2 lam,
      TauCeti.map_hallLittlewoodP, map_zero,
      TauCeti.hallLittlewoodP_eval_zero_ofPartition] at hdef_R
    rw [← TauCeti.hallLittlewoodP_eval_one (Polynomial ℤ) 2 lam, TauCeti.map_hallLittlewoodP,
      map_one, TauCeti.hallLittlewoodP_eval_one] at hdef_R
    exact hdef_R

/-- **Edge `q = 0` of the Specialization Square (L1583)**: $P_{(a, b)}(0, t)$ coincides with
`TauCeti.hallLittlewoodP K 2 (ofPartition (twoPartPartition a b hab)) t`, and specializes at
$t = 0, 1$ to $s_{(a,b)}$ and $m_{(a,b)}$. -/
theorem macdonald_hallLittlewood_specialization {K : Type*} [Field K] (t : K) {a b : ℕ}
    (hab : b ≤ a) :
    TauCeti.macdonaldPolyFinTwo 0 t a b =
        TauCeti.hallLittlewoodP K 2
          (YoungDiagram.ofPartition (TauCeti.twoPartPartition a b hab)) t ∧
      TauCeti.hallLittlewoodP K 2 (YoungDiagram.ofPartition (TauCeti.twoPartPartition a b hab)) 0 =
        TauCeti.schurPoly (Fin 2) K (TauCeti.twoPartPartition a b hab) ∧
      TauCeti.hallLittlewoodP K 2 (YoungDiagram.ofPartition (TauCeti.twoPartPartition a b hab)) 1 =
        MvPolynomial.msymm (Fin 2) K (TauCeti.twoPartPartition a b hab) :=
  ⟨(TauCeti.macdonaldPolyFinTwo_zero_left t hab).trans
      (hallLittlewoodP_twoPartPartition t hab).symm,
    TauCeti.hallLittlewoodP_eval_zero_ofPartition K 2 (TauCeti.twoPartPartition a b hab),
    TauCeti.hallLittlewoodP_eval_one K 2 (TauCeti.twoPartPartition a b hab)⟩

/-- **Edge `t = 0` of the Specialization Square (L1584)**: $P_{(a, b)}(q, 0)$ is the
$q$-Whittaker polynomial (`TauCeti.macdonaldPolyFinTwo_zero_right`), matching $s_{(a, b)}$ at
$(0, 0)$. -/
theorem macdonald_qWhittaker_specialization {K : Type*} [Field K] (q : K) {a b : ℕ} (hab : b ≤ a) :
    TauCeti.macdonaldPolyFinTwo q 0 a b =
        (X 0 * X 1) ^ b *
          ∑ r ∈ Finset.range (a - b + 1),
            C (if r = 0 ∨ a - b ≤ r then 1
                else TauCeti.qPochhammer (q ^ (a - b - r + 1)) q r /
                  TauCeti.qPochhammer q q r) *
              X 0 ^ (a - b - r) * X 1 ^ r ∧
      TauCeti.macdonaldPolyFinTwo 0 0 a b =
        TauCeti.schurPoly (Fin 2) K (TauCeti.twoPartPartition a b hab) := by
  refine ⟨TauCeti.macdonaldPolyFinTwo_zero_right q a b, ?_⟩
  rw [TauCeti.macdonaldPolyFinTwo_zero_left 0 hab]
  simp

private theorem tendsto_qPochhammer_one_sub_mul_pow {t : ℝ} (_ht : t ≠ 1) (m r : ℕ) :
    Filter.Tendsto (fun q : ℝ ↦ TauCeti.qPochhammer (q ^ m * t) q r)
      (nhds 1) (nhds ((1 - t) ^ r)) := by
  have hprod : (fun q : ℝ ↦ TauCeti.qPochhammer (q ^ m * t) q r) =
      fun q : ℝ ↦ ∏ k ∈ Finset.range r, (1 - q ^ m * t * q ^ k) := by
    funext q
    rw [TauCeti.qPochhammer_def]
  rw [hprod]
  have hlim : (1 - t) ^ r = ∏ _k ∈ Finset.range r, (1 - t) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hlim]
  refine tendsto_finsetProd (Finset.range r) fun k _ ↦ ?_
  have hm : Filter.Tendsto (fun q : ℝ ↦ q ^ m) (nhds 1) (nhds 1) := by
    simpa using (continuous_pow (M := ℝ) m).tendsto (1 : ℝ)
  have hk : Filter.Tendsto (fun q : ℝ ↦ q ^ k) (nhds 1) (nhds 1) := by
    simpa using (continuous_pow (M := ℝ) k).tendsto (1 : ℝ)
  simpa using (tendsto_const_nhds.sub ((hm.mul tendsto_const_nhds).mul hk))

private theorem prod_range_succ_eq_factorial (r : ℕ) :
    (∏ k ∈ Finset.range r, (k + 1)) = r.factorial := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

private theorem prod_range_shift_div_factorial_eq_choose (d r : ℕ) (hr : r ≤ d) :
    (∏ k ∈ Finset.range r, (((d - r + 1 + k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) =
      (d.choose r : ℝ) := by
  rw [Finset.prod_div_distrib]
  have hnum_nat : (∏ k ∈ Finset.range r, (d - r + 1 + k)) = d.descFactorial r := by
    rw [Nat.descFactorial_eq_prod_range, ← Finset.prod_range_reflect (fun k ↦ d - r + 1 + k) r]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkr : k < r := Finset.mem_range.mp hk
    omega
  have hnum : (∏ k ∈ Finset.range r, ((d - r + 1 + k : ℕ) : ℝ)) = (d.descFactorial r : ℝ) := by
    rw [← Nat.cast_prod, hnum_nat]
  have hden : (∏ k ∈ Finset.range r, ((k + 1 : ℕ) : ℝ)) = (r.factorial : ℝ) := by
    rw [← Nat.cast_prod, prod_range_succ_eq_factorial r]
  rw [hnum, hden, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  exact mul_div_cancel_left₀ (d.choose r : ℝ) hfac

/-- **Edge `q → 1` (`t ≠ 1`) on two-variable Macdonald coefficients**: for `r ≤ d` and `t ≠ 1`,
`macdonaldCoeffFinTwo q t d r → Nat.choose d r` as `q → 1` within `𝓝[≠] 1`. -/
theorem tendsto_macdonaldCoeffFinTwo_elementary {t : ℝ} (ht : t ≠ 1) {d r : ℕ} (hr : r ≤ d) :
    Filter.Tendsto (fun q : ℝ ↦ TauCeti.macdonaldCoeffFinTwo q t d r)
      (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds (Nat.choose d r : ℝ)) := by
  by_cases hbd : r = 0 ∨ d ≤ r
  · have hchoose : (d.choose r : ℝ) = 1 := by
      rcases hbd with rfl | hdr
      · simp
      · obtain rfl : r = d := le_antisymm hr hdr
        simp
    rw [hchoose]
    have heq : (fun q : ℝ ↦ TauCeti.macdonaldCoeffFinTwo q t d r) = fun _ ↦ (1 : ℝ) := by
      funext q
      rw [TauCeti.macdonaldCoeffFinTwo_def, ite_eq_left hbd]
    rw [heq]
    exact tendsto_const_nhds
  · have hr0 : 0 < r := by omega
    have hrd : r < d := by omega
    have h_eq : (fun q : ℝ ↦ TauCeti.macdonaldCoeffFinTwo q t d r) =
        fun q : ℝ ↦
          (TauCeti.qPochhammer t q r / TauCeti.qPochhammer (q ^ (d - r) * t) q r) *
            (∏ k ∈ Finset.range r, ((1 - q ^ (d - r + 1 + k)) / (1 - q ^ (k + 1)))) := by
      funext q
      rw [TauCeti.macdonaldCoeffFinTwo_of_pos_of_lt q t hr0 hrd, Finset.prod_div_distrib,
        TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, TauCeti.qPochhammer_def,
        TauCeti.qPochhammer_def]
      have hnum : (∏ k ∈ Finset.range r, (1 - q ^ (d - r + 1) * q ^ k)) =
          ∏ k ∈ Finset.range r, (1 - q ^ (d - r + 1 + k)) :=
        Finset.prod_congr rfl fun k _ ↦ by rw [← pow_add]
      have hden : (∏ k ∈ Finset.range r, (1 - q * q ^ k)) =
          ∏ k ∈ Finset.range r, (1 - q ^ (k + 1)) :=
        Finset.prod_congr rfl fun k _ ↦ by rw [← pow_succ']
      rw [hnum, hden]
      ring
    rw [h_eq]
    have h1t : (1 - t) ^ r ≠ 0 := pow_ne_zero r (sub_ne_zero.mpr ht.symm)
    have hleft : Filter.Tendsto
        (fun q : ℝ ↦ TauCeti.qPochhammer t q r / TauCeti.qPochhammer (q ^ (d - r) * t) q r)
        (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds 1) := by
      have hnum : Filter.Tendsto (fun q : ℝ ↦ TauCeti.qPochhammer t q r)
          (nhds 1) (nhds ((1 - t) ^ r)) := by
        simpa using tendsto_qPochhammer_one_sub_mul_pow ht 0 r
      have hden := tendsto_qPochhammer_one_sub_mul_pow ht (d - r) r
      have hdiv : Filter.Tendsto
          (fun q : ℝ ↦ TauCeti.qPochhammer t q r / TauCeti.qPochhammer (q ^ (d - r) * t) q r)
          (nhds 1) (nhds ((1 - t) ^ r / (1 - t) ^ r)) :=
        hnum.div hden h1t
      rw [div_self h1t] at hdiv
      exact hdiv.mono_left nhdsWithin_le_nhds
    have hright : Filter.Tendsto
        (fun q : ℝ ↦ ∏ k ∈ Finset.range r, ((1 - q ^ (d - r + 1 + k)) / (1 - q ^ (k + 1))))
        (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds (d.choose r : ℝ)) := by
      rw [← prod_range_shift_div_factorial_eq_choose d r hr]
      exact tendsto_finsetProd (Finset.range r) fun k _ ↦
        tendsto_one_sub_pow_div_one_sub_pow (d - r + 1 + k) (Nat.succ_ne_zero k)
    simpa using hleft.mul hright

/-- **Edge `q → 1` (`t ≠ 1`) of the Specialization Square (L1582, coefficient convergence)**:
each monomial coefficient of `TauCeti.macdonaldPolyFinTwo q t a b` converges as `q → 1` (`q ≠ 1`,
`t ≠ 1`) to the corresponding coefficient of $e_{(a, b)'}(x_0, x_1)$. -/
theorem tendsto_coeff_macdonaldPolyFinTwo_elementary {t : ℝ} (ht : t ≠ 1) {a b : ℕ} (hab : b ≤ a)
    (m : Fin 2 →₀ ℕ) :
    Filter.Tendsto (fun q : ℝ ↦ (TauCeti.macdonaldPolyFinTwo q t a b).coeff m)
      (nhdsWithin 1 {(1 : ℝ)}ᶜ)
      (nhds ((((TauCeti.twoPartPartition a b hab).conjugate.parts.map
        (MvPolynomial.esymm (Fin 2) ℝ)).prod).coeff m)) := by
  have he_sum : ((TauCeti.twoPartPartition a b hab).conjugate.parts.map
        (MvPolynomial.esymm (Fin 2) ℝ)).prod =
      ∑ r ∈ Finset.range (a - b + 1),
        (Nat.choose (a - b) r : ℝ) •
          ((X 0 * X 1 : MvPolynomial (Fin 2) ℝ) ^ b * X 0 ^ (a - b - r) * X 1 ^ r) := by
    rw [prod_conjugate_parts_esymm_twoPartPartition hab, add_comm (X 0) (X 1), add_pow,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_eq_C_mul]
    simp only [← map_natCast (C : ℝ →+* MvPolynomial (Fin 2) ℝ)]
    ring
  have hP_sum (q : ℝ) : TauCeti.macdonaldPolyFinTwo q t a b =
      ∑ r ∈ Finset.range (a - b + 1),
        TauCeti.macdonaldCoeffFinTwo q t (a - b) r •
          ((X 0 * X 1 : MvPolynomial (Fin 2) ℝ) ^ b * X 0 ^ (a - b - r) * X 1 ^ r) := by
    rw [TauCeti.macdonaldPolyFinTwo_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_eq_C_mul]
    ring
  simp_rw [hP_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, he_sum,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_smul]
  have hsum_tend : ∀ N : ℕ, (∀ r ∈ Finset.range N, r ≤ a - b) →
      Filter.Tendsto
        (fun q : ℝ ↦ ∑ r ∈ Finset.range N,
          TauCeti.macdonaldCoeffFinTwo q t (a - b) r •
            (((X 0 * X 1 : MvPolynomial (Fin 2) ℝ) ^ b * X 0 ^ (a - b - r) * X 1 ^ r).coeff m))
        (nhdsWithin 1 {(1 : ℝ)}ᶜ)
        (nhds (∑ r ∈ Finset.range N,
          (Nat.choose (a - b) r : ℝ) •
            (((X 0 * X 1 : MvPolynomial (Fin 2) ℝ) ^ b * X 0 ^ (a - b - r) *
              X 1 ^ r).coeff m))) := by
    intro N hN
    induction N with
    | zero => simp
    | succ N ih =>
      simp only [Finset.sum_range_succ, smul_eq_mul]
      refine (ih fun r hr ↦ hN r (Finset.mem_range.mpr
        ((Finset.mem_range.mp hr).trans (Nat.lt_succ_self N)))).add ?_
      exact (tendsto_macdonaldCoeffFinTwo_elementary ht
        (hN N (Finset.mem_range.mpr (Nat.lt_succ_self N)))).mul tendsto_const_nhds
  exact hsum_tend (a - b + 1) fun r hr ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)

/-- **Edge `q → 1` (`t ≠ 1`) of the Specialization Square (L1582, pointwise evaluation)**:
for every `x : Fin 2 → ℝ`, evaluating `macdonaldPolyFinTwo q t a b` at `x` converges as `q → 1`
to `e_{(a, b)'}(x)`. -/
theorem tendsto_eval_macdonaldPolyFinTwo_elementary {t : ℝ} (ht : t ≠ 1) {a b : ℕ} (hab : b ≤ a)
    (x : Fin 2 → ℝ) :
    Filter.Tendsto (fun q : ℝ ↦ MvPolynomial.eval x (TauCeti.macdonaldPolyFinTwo q t a b))
      (nhdsWithin 1 {(1 : ℝ)}ᶜ)
      (nhds (MvPolynomial.eval x (((TauCeti.twoPartPartition a b hab).conjugate.parts.map
        (MvPolynomial.esymm (Fin 2) ℝ)).prod))) := by
  have he_eval : MvPolynomial.eval x
      (((TauCeti.twoPartPartition a b hab).conjugate.parts.map
        (MvPolynomial.esymm (Fin 2) ℝ)).prod) =
      (x 0 * x 1) ^ b * ∑ r ∈ Finset.range (a - b + 1),
        (Nat.choose (a - b) r : ℝ) * x 0 ^ (a - b - r) * x 1 ^ r := by
    rw [prod_conjugate_parts_esymm_twoPartPartition hab, map_mul, map_pow, map_mul, eval_X,
      eval_X, map_pow, map_add, eval_X, eval_X]
    congr 1
    rw [add_comm (x 0) (x 1), add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hP_eval (q : ℝ) : MvPolynomial.eval x (TauCeti.macdonaldPolyFinTwo q t a b) =
      (x 0 * x 1) ^ b * ∑ r ∈ Finset.range (a - b + 1),
        TauCeti.macdonaldCoeffFinTwo q t (a - b) r * x 0 ^ (a - b - r) * x 1 ^ r := by
    rw [TauCeti.macdonaldPolyFinTwo_def, map_mul, map_pow, map_mul, eval_X, eval_X, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [mul_assoc]
  simp_rw [hP_eval, he_eval]
  refine tendsto_const_nhds.mul ?_
  have hsum_tend : ∀ N : ℕ, (∀ r ∈ Finset.range N, r ≤ a - b) →
      Filter.Tendsto
        (fun q : ℝ ↦ ∑ r ∈ Finset.range N,
          TauCeti.macdonaldCoeffFinTwo q t (a - b) r * x 0 ^ (a - b - r) * x 1 ^ r)
        (nhdsWithin 1 {(1 : ℝ)}ᶜ)
        (nhds (∑ r ∈ Finset.range N,
          (Nat.choose (a - b) r : ℝ) * x 0 ^ (a - b - r) * x 1 ^ r)) := by
    intro N hN
    induction N with
    | zero => simp
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      refine (ih fun r hr ↦ hN r (Finset.mem_range.mpr
        ((Finset.mem_range.mp hr).trans (Nat.lt_succ_self N)))).add ?_
      exact ((tendsto_macdonaldCoeffFinTwo_elementary ht
        (hN N (Finset.mem_range.mpr (Nat.lt_succ_self N)))).mul tendsto_const_nhds).mul
          tendsto_const_nhds
  exact hsum_tend (a - b + 1) fun r hr ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)

/-- Real-exponent derivative limit: as `t → 1` in `𝓝[≠] (1 : ℝ)`, `(1 - t ^ p) / (1 - t) → p`. -/
theorem tendsto_one_sub_rpow_div_one_sub (p : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ (1 - t ^ p) / (1 - t))
      (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds p) := by
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ p) p 1 := by
    simpa using Real.hasDerivAt_rpow_const (Or.inl one_ne_zero : (1 : ℝ) ≠ 0 ∨ 1 ≤ p)
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t - 1 ≠ 0 := sub_ne_zero.mpr ht
  have ht'' : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  simp only [slope, vsub_eq_sub, smul_eq_mul, Real.one_rpow]
  field_simp [ht', ht'']
  ring

/-- Real-exponent ratio limit: for `q ≠ 0`, as `t → 1` in `𝓝[≠] (1 : ℝ)`,
`(1 - t ^ p) / (1 - t ^ q) → p / q`. -/
theorem tendsto_one_sub_rpow_div_one_sub_rpow (p : ℝ) {q : ℝ} (hq : q ≠ 0) :
    Filter.Tendsto (fun t : ℝ ↦ (1 - t ^ p) / (1 - t ^ q))
      (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds (p / q)) := by
  have hlim := (tendsto_one_sub_rpow_div_one_sub p).div (tendsto_one_sub_rpow_div_one_sub q) hq
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_div_div_cancel_right₀ (sub_ne_zero.mpr (Ne.symm ht)) _ _

private theorem rpow_natCast_mul_pow_nat {t : ℝ} (ht0 : 0 < t) (α : ℝ) (k m : ℕ) :
    (t ^ α) ^ k * t ^ m = t ^ (α * k + m) := by
  rw [← Real.rpow_natCast (t ^ α) k, ← Real.rpow_mul ht0.le, ← Real.rpow_natCast t m,
    ← Real.rpow_add ht0]

private theorem rpow_natCast_mul_self {t : ℝ} (ht0 : 0 < t) (α : ℝ) (k : ℕ) :
    (t ^ α) ^ k * t = t ^ (α * k + 1) := by
  simpa using rpow_natCast_mul_pow_nat ht0 α k 1

/-- **Corner `(1, 1)` Jack specialization (arbitrary shape `lam` and `n ≥ ℓ(lam)`, L1585,
`fig:square`)**: setting `q = t ^ α` (`α > 0`, `θ = α⁻¹`) and taking `t → 1`, the elliptic
left-hand side converges to `MvPolynomial.eval 1 (jackPolyPart n θ lam)`. -/
theorem tendsto_elliptic_jack_principal {n m : ℕ} (lam : m.Partition) (hlam : lam.parts.card ≤ n)
    {α : ℝ} (hα : 0 < α) :
    let μ := YoungDiagram.ofPartition lam
    Filter.Tendsto
        (fun t : ℝ ↦
          ∏ b ∈ μ.cells,
            ((1 - (t ^ α) ^ μ.coarmLength b * t ^ (n - μ.colegLength b)) /
              (1 - (t ^ α) ^ μ.armLength b * t ^ (μ.legLength b + 1))))
        (nhdsWithin 1 {(1 : ℝ)}ᶜ)
        (nhds (MvPolynomial.eval (fun _ : Fin n ↦ (1 : ℝ)) (TauCeti.jackPolyPart n α⁻¹ lam))) := by
  intro μ
  have hθ : 0 < α⁻¹ := inv_pos.mpr hα
  rw [TauCeti.eval_one_jackPolyPart_eq_prod n hθ lam]
  have hIoi : Set.Ioi (0 : ℝ) ∈ nhdsWithin (1 : ℝ) {(1 : ℝ)}ᶜ :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hlim : Filter.Tendsto
      (fun t : ℝ ↦ ∏ b ∈ μ.cells,
        ((1 - t ^ (α * μ.coarmLength b + (n - μ.colegLength b : ℕ))) /
          (1 - t ^ (α * μ.armLength b + (μ.legLength b + 1 : ℕ)))))
      (nhdsWithin 1 {(1 : ℝ)}ᶜ)
      (nhds (∏ b ∈ μ.cells,
        (((n : ℝ) * α⁻¹ + (b.2 : ℝ) - α⁻¹ * (b.1 : ℝ)) / TauCeti.jackLowerHook α⁻¹ lam b))) := by
    refine tendsto_finsetProd μ.cells fun b hb ↦ ?_
    have hden_ne : α * (μ.armLength b : ℝ) + ((μ.legLength b + 1 : ℕ) : ℝ) ≠ 0 := by
      have h1 : (0 : ℝ) ≤ α * (μ.armLength b : ℝ) := mul_nonneg hα.le (Nat.cast_nonneg _)
      have h2 : (1 : ℝ) ≤ ((μ.legLength b + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_pos (μ.legLength b)
      linarith
    have hq_eq :
        (α * (μ.coarmLength b : ℝ) + ((n - μ.colegLength b : ℕ) : ℝ)) /
            (α * (μ.armLength b : ℝ) + ((μ.legLength b + 1 : ℕ) : ℝ)) =
          ((n : ℝ) * α⁻¹ + (b.2 : ℝ) - α⁻¹ * (b.1 : ℝ)) / TauCeti.jackLowerHook α⁻¹ lam b := by
      have hb_mem : b ∈ μ := (YoungDiagram.mem_cells _).mp hb
      have hblt : b.1 < n := by
        have hcol : μ.colLen 0 = lam.parts.card := YoungDiagram.colLen_zero_ofPartition lam
        exact (YoungDiagram.lt_colLen_zero_of_mem hb_mem).trans_le (hcol ▸ hlam)
      rw [YoungDiagram.coarmLength_eq_snd hb_mem, YoungDiagram.colegLength_eq_fst hb_mem,
        TauCeti.jackLowerHook_apply, TauCeti.jackArm_def, TauCeti.jackLeg_def,
        Nat.cast_sub hblt.le, Nat.cast_add, Nat.cast_one]
      dsimp only [μ]
      field_simp [hα.ne']
      ring
    rw [← hq_eq]
    exact tendsto_one_sub_rpow_div_one_sub_rpow _ hden_ne
  refine hlim.congr' ?_
  filter_upwards [hIoi] with t ht0
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [rpow_natCast_mul_pow_nat ht0 α (μ.coarmLength b) (n - μ.colegLength b),
    rpow_natCast_mul_pow_nat ht0 α (μ.armLength b) (μ.legLength b + 1)]

/-- **Corner `(1, 1)` Jack specialization for two-variable Macdonald polynomials (L1585,
`fig:square`)**: for `b ≤ a` and `α > 0`, evaluating `TauCeti.macdonaldPolyFinTwo (t ^ α) t a b`
along the curve `q = t ^ α` at `(1, t)` converges as `t → 1` (`t ≠ 1`) to
`MvPolynomial.eval 1 (TauCeti.jackPolyPart 2 α⁻¹ (twoPartPartition a b hab))`. -/
theorem tendsto_macdonald_fin_two_jack_principal {a b : ℕ} (hab : b ≤ a) {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto
      (fun t : ℝ ↦ MvPolynomial.eval (fun k : Fin 2 ↦ t ^ (k : ℕ))
        (TauCeti.macdonaldPolyFinTwo (t ^ α) t a b))
      (nhdsWithin 1 {(1 : ℝ)}ᶜ)
      (nhds (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℝ))
        (TauCeti.jackPolyPart 2 α⁻¹ (TauCeti.twoPartPartition a b hab)))) := by
  let lam := TauCeti.twoPartPartition a b hab
  let μ := YoungDiagram.ofPartition lam
  have hcard : lam.parts.card ≤ 2 := TauCeti.card_parts_twoPartPartition_le a b hab
  have hIoi : Set.Ioi (0 : ℝ) ∈ nhdsWithin (1 : ℝ) {(1 : ℝ)}ᶜ :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hrpow_ne : ∀ {t : ℝ}, 0 < t → t ≠ 1 → ∀ {p : ℝ}, 0 < p → 1 - t ^ p ≠ 0 := by
    intro t ht0 ht1 p hp
    rcases lt_or_gt_of_ne ht1 with hlt | hgt
    · exact sub_ne_zero.mpr (Real.rpow_lt_one ht0.le hlt hp).ne'
    · exact sub_ne_zero.mpr (Real.one_lt_rpow hgt hp).ne
  have hell := tendsto_elliptic_jack_principal lam hcard hα
  have hpow : Filter.Tendsto (fun t : ℝ ↦ t ^ μ.rowWeight) (nhdsWithin 1 {(1 : ℝ)}ᶜ)
      (nhds (1 : ℝ)) := by
    simpa using ((continuous_pow μ.rowWeight).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hmul : Filter.Tendsto
      (fun t : ℝ ↦ t ^ μ.rowWeight * ∏ c ∈ μ.cells,
        ((1 - (t ^ α) ^ μ.coarmLength c * t ^ (2 - μ.colegLength c)) /
          (1 - (t ^ α) ^ μ.armLength c * t ^ (μ.legLength c + 1))))
      (nhdsWithin 1 {(1 : ℝ)}ᶜ)
      (nhds (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℝ)) (TauCeti.jackPolyPart 2 α⁻¹ lam))) := by
    simpa using hpow.mul hell
  refine hmul.congr' ?_
  filter_upwards [hIoi, self_mem_nhdsWithin] with t ht0 ht1
  have hq : ∀ m : ℕ, 1 ≤ m → 1 - (t ^ α) ^ m ≠ 0 := fun m hm ↦ by
    rw [← Real.rpow_natCast (t ^ α) m, ← Real.rpow_mul ht0.le]
    exact hrpow_ne ht0 ht1 (mul_pos hα (Nat.cast_pos.mpr hm))
  have ht : ∀ r : ℕ, 1 ≤ r → r ≤ a - b - 1 →
      TauCeti.qPochhammer ((t ^ α) ^ (a - b - r) * t) (t ^ α) r ≠ 0 := fun r _ _ ↦ by
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    rw [mul_assoc, mul_comm t ((t ^ α) ^ k), ← mul_assoc, ← pow_add,
      rpow_natCast_mul_self ht0 α (a - b - r + k)]
    exact hrpow_ne ht0 ht1 (by positivity)
  have htd : TauCeti.qPochhammer t (t ^ α) (a - b) ≠ 0 := by
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    rw [mul_comm t ((t ^ α) ^ k), rpow_natCast_mul_self ht0 α k]
    exact hrpow_ne ht0 ht1 (by positivity)
  have hhook : ∀ c ∈ μ.cells,
      1 - (t ^ α) ^ μ.armLength c * t ^ (μ.legLength c + 1) ≠ 0 := fun c _ ↦ by
    rw [rpow_natCast_mul_pow_nat ht0 α (μ.armLength c) (μ.legLength c + 1)]
    exact hrpow_ne ht0 ht1 (by positivity)
  exact (macdonald_fin_two_principal_eq_elliptic hab hq ht htd hhook).2.symm

end SpecializationSquare

/-! ### Concrete Non-Vacuity Witnesses Unifying Sections 1–4 -/

section Witnesses

/-- Concrete witness on shape `(2, 0)` over `ℚ` unifying the elliptic principal evaluation at
`(q, t) = (1/2, 1/3)` with all exact specialization edges (`t = 1`, `q = t`, `q = 0`, `t = 0`). -/
theorem macdonaldSquare_two_zero_witness :
    MvPolynomial.eval (fun k : Fin 2 ↦ (1 / 3 : ℚ) ^ (k : ℕ))
        (TauCeti.macdonaldPolyFinTwo (1 / 2) (1 / 3) 2 0) = 68 / 45 ∧
      TauCeti.macdonaldPolyFinTwo (1 / 2 : ℚ) 1 2 0 =
        MvPolynomial.msymm (Fin 2) ℚ (TauCeti.twoPartPartition 2 0 (Nat.zero_le 2)) ∧
      TauCeti.macdonaldPolyFinTwo (1 / 2 : ℚ) (1 / 2) 2 0 =
        TauCeti.schurPoly (Fin 2) ℚ (TauCeti.twoPartPartition 2 0 (Nat.zero_le 2)) ∧
      TauCeti.macdonaldPolyFinTwo (0 : ℚ) (1 / 3) 2 0 =
        TauCeti.hallLittlewoodP ℚ 2
          (YoungDiagram.ofPartition (TauCeti.twoPartPartition 2 0 (Nat.zero_le 2))) (1 / 3) ∧
      TauCeti.macdonaldPolyFinTwo (0 : ℚ) 0 2 0 =
        TauCeti.schurPoly (Fin 2) ℚ (TauCeti.twoPartPartition 2 0 (Nat.zero_le 2)) := by
  have heval : MvPolynomial.eval (fun k : Fin 2 ↦ (1 / 3 : ℚ) ^ (k : ℕ))
      (TauCeti.macdonaldPolyFinTwo (1 / 2) (1 / 3) 2 0) = 68 / 45 := by
    have hfun : (fun k : Fin 2 ↦ (1 / 3 : ℚ) ^ (k : ℕ)) = ![1, (1 / 3 : ℚ)] := by
      ext k
      fin_cases k <;> simp
    rw [hfun, TauCeti.eval_principal_macdonaldPolyFinTwo_two_zero_rat]
  have hqq : ∀ r : ℕ, 1 ≤ r → r ≤ 2 - 0 - 1 →
      TauCeti.qPochhammer (1 / 2 : ℚ) (1 / 2) r *
        TauCeti.qPochhammer ((1 / 2 : ℚ) ^ (2 - 0 - r + 1)) (1 / 2) r ≠ 0 := by
    intro r _ _
    obtain rfl : r = 1 := by omega
    rw [TauCeti.qPochhammer_one, TauCeti.qPochhammer_one]
    norm_num
  exact ⟨heval,
    TauCeti.macdonaldPolyFinTwo_one_right (1 / 2 : ℚ) (Nat.zero_le 2),
    TauCeti.macdonaldPolyFinTwo_self (Nat.zero_le 2) hqq,
    (macdonald_hallLittlewood_specialization (1 / 3 : ℚ) (Nat.zero_le 2)).1,
    (macdonald_qWhittaker_specialization (1 / 2 : ℚ) (Nat.zero_le 2)).2⟩

/-- Concrete witness on `lambda54432` and `n = 5` over `ℚ`: connects the principal Schur
specialization `t = 2` with `polynomialVersion_fiveFourFourThreeTwo_witness` and the `t = 1`
integer evaluation with `integerVersion_fiveFourFourThreeTwo_witness`. -/
theorem macdonaldSquare_fiveFourFourThreeTwo_schur_witness :
    MvPolynomial.eval (fun k : Fin 5 ↦ (2 : ℚ) ^ (k : ℕ))
        (TauCeti.diagramSchurPoly 5 ℚ lambda54432) =
      (2 : ℚ) ^ lambda54432.rowWeight *
        (∏ i ∈ Finset.range 5, ∏ j ∈ Finset.Ico (i + 1) 5,
          ((1 - (2 : ℚ) ^ (lambda54432.rowLen i - lambda54432.rowLen j + (j - i))) /
            (1 - (2 : ℚ) ^ (j - i)))) ∧
    MvPolynomial.eval 1 (TauCeti.diagramSchurPoly 5 ℚ lambda54432) =
      (Nat.card (TauCeti.BoundedSSYT 5 lambda54432) : ℚ) ∧
    MvPolynomial.eval 1 (TauCeti.diagramSchurPoly 5 ℚ lambda54432) =
      ∏ b ∈ lambda54432.cells,
        (((5 : ℚ) + YoungDiagram.cellContent b) / (lambda54432.hookLength b : ℚ)) := by
  have hcol0 : lambda54432.colLen 0 ≤ 5 := lambda54432_witness.2.2.2.2.2.2.1.le
  have hhook : ∀ b ∈ lambda54432.cells, 1 - (2 : ℚ) ^ lambda54432.hookLength b ≠ 0 := by
    intro b _
    have hlt : (1 : ℚ) < (2 : ℚ) ^ lambda54432.hookLength b :=
      one_lt_pow₀ (by norm_num) (lambda54432.hookLength_pos b).ne'
    exact sub_ne_zero.mpr hlt.ne
  have hdiff : ∀ i ∈ Finset.range 5, ∀ j ∈ Finset.Ico (i + 1) 5,
      1 - (2 : ℚ) ^ (j - i) ≠ 0 := by
    intro i _ j hj
    have hlt : (1 : ℚ) < (2 : ℚ) ^ (j - i) :=
      one_lt_pow₀ (by norm_num) (by have := Finset.mem_Ico.mp hj; omega)
    exact sub_ne_zero.mpr hlt.ne
  have hS := schur_principal_eq_mul_polynomialVersion hcol0 hhook hdiff
  have h1 := schur_eval_one_eq_integerVersion (K := ℚ) hcol0
  exact ⟨hS.2, h1.1, h1.2.1⟩

end Witnesses

end Papers.arxiv_2203_00223
