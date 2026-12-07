module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Hannah E. Burson,
   Amanda Folsom, Chi-Yun Hsu, Isabella Negrini, Boya Wen, "Mock theta functions and related
   combinatorics", arXiv:2202.03329, https://arxiv.org/abs/2202.03329. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03329.SeriesDefs
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Ramanujan's Mock Theta Function $\omega(q)$ and Beck-Type Companion Identities

Lean 4 formalization (under standard Lean axioms) of the Section 2 $2$-modular Ferrers benchmark
and Section 3 combinatorial and analytic identities for $\omega(q)$ (`arXiv:2202.03329v2`).

## Main declarations & source correspondence
- Section 2: `example_twoMod_diagram_nineteen`.
- Fine / Andrews--Dixit--Yee: `mul_mockThetaOmega_eq_aOmegaSeries`,
  `bOmegaSeries_eq_aOmegaSeries`, `bOmegaCount_eq_aOmegaCount`.
- Lemma 3.1: `aOmegaEquivAOmegaTwo`, `parts_aOmegaEquivAOmegaTwo_symm`,
  `firstRow_aOmegaEquivAOmegaTwo`, `card_parts_eq_numRows_add_numRowsWithTwo`,
  `aOmegaCount_eq_aOmegaTwoCount`, `aOmegaBivarSeries_eq_aOmegaTwoBivarSeries_mul`.
- Andrews--Yee bivariate identities (`\eqref{BzA2}`, `\eqref{nozprod}`, `\eqref{eqn_BzA2}`):
  `bOmegaBivarSeries_eq_aOmegaTwoTildeBivarSeries`,
  `aOmegaTwoTildeBivarSeries_eq_aOmegaTwoBivarSeries`,
  `bOmegaBivarSeries_eq_aOmegaTwoBivarSeries`, `aOmegaTwoColBivar_eq_aOmegaTwoBivar`,
  `aOmegaTwoTildeBivarSeries_eq_tsum_bivar`, `aOmegaTwoBivarSeries_eq_tsum_bivar`,
  `aOmegaBivarSeries_eq_tsum_bivar`, `bOmegaBivarSeries_eq_tsum_bivar`,
  `bOmegaBivar_eq_aOmegaTwoBivar`, `sum_parts_bOmegaSet_eq_sum_numRows_aOmegaTwoSet`.
- Theorem 3.2 & four proofs: `excess_parts_aOmega_bOmega`,
  `excess_parts_aOmega_bOmega_eq_filter_gt_one`, `hasDerivAt_aOmega_sub_bOmega_one`,
  `deriv_aOmega_sub_bOmega_eq_proof_one`, `deriv_aOmega_sub_bOmega_eq_log_sum`,
  `card_aOmegaTwo_ones_pairs`, `sum_numCols_sub_count_one_eq_sum_numRowsWithTwo`,
  `sum_mul_aOmegaBivar_sub_bOmegaBivar_eq`.
- Corollaries 3.4 & 3.5:
  `excess_parts_aOmega_aOmegaTwo_eq_card_rectPairs`,
  `excess_parts_aOmega_bOmega_eq_card_rectPairs`,
  `counterexample_unguarded_corollary_c1_at_four`,
  `counterexample_unguarded_corollary_c2_at_four`.

## Formalization Notes
In Corollaries 3.4 and 3.5 (`main.tex`, lines 372--376), the prose
restatement omits the bound $2j + 1 < 2k$ from `\eqref{eqn_d(A-B)dz2}` (line 349): inserting
$(2j + 1)^b$ as $2$-modular rows requires $\eta_1 < 2\xi_1$ (Cor. 3.4) and $\eta_1 < 2\lambda_1$
(Cor. 3.5). At $n = 4$, the excess is $0$, whereas unguarded pairs $(\xi=(1,\emptyset),\eta=(3))$
and $(\lambda=(1),\eta=(3))$ give $1 \ne 0$. Both the repaired corollaries and the $n = 4$
counterexamples are formalized below.
-/

public section

open scoped BigOperators Finset
open Finset Filter Metric
open TauCeti (qPochhammer qPochhammerInf qPochhammer_zero qPochhammer_one qPochhammer_succ
  qPochhammer_succ_left qPochhammer_def qPochhammer_pos qPochhammer_ne_zero_iff
  qPochhammerInf_ne_zero_of_norm_lt_one qPochhammerInf_eq_mul_shift
  qPochhammerInf_eq_qPochhammer_mul tendsto_qPochhammer tendsto_qPochhammerInf_of_tendsto_zero)

namespace Papers.arxiv_2202_03329

private abbrev mulLeL := @mul_le_mul_of_nonneg_left
private abbrev mulLeR := @mul_le_mul_of_nonneg_right
private abbrev mulLe1 := @mul_le_of_le_one_right

/-! ### Section 2 Benchmark on $2$-Modular Ferrers Diagrams -/

/-- Concrete verification on $\lambda = (5, 4, 3, 3, 2, 2) \vdash 19$ of its $2$-modular Ferrers
diagram row lengths `[3, 2, 2, 2, 1, 1]`, box entries, conjugate partition `{6, 6, 4, 2, 1}`, and
Durfee square side length `3`. -/
theorem example_twoMod_diagram_nineteen :
    ∃ p : (19 : ℕ).Partition,
      p.parts = ({5, 4, 3, 3, 2, 2} : Multiset ℕ) ∧
        (twoModDiagram p).rowLens = [3, 2, 2, 2, 1, 1] ∧
        ((List.range 6).map fun i ↦
          (List.range ((twoModDiagram p).rowLen i)).map fun j ↦ twoModEntry p (i, j)) =
            [[1, 2, 2], [2, 2], [1, 2], [1, 2], [2], [2]] ∧
        p.conjugate.parts = ({6, 6, 4, 2, 1} : Multiset ℕ) ∧ p.durfee = 3 := by
  let p : (19 : ℕ).Partition := ⟨([5, 4, 3, 3, 2, 2] : List ℕ), by decide, by decide⟩
  have hrow i : (YoungDiagram.ofPartition p).rowLen i = [5, 4, 3, 3, 2, 2].getD i 0 := by
    rw [YoungDiagram.rowLen_ofPartition, show p.parts.sort (· ≥ ·) = [5, 4, 3, 3, 2, 2] from
      List.mergeSort_eq_self (· ≥ ·) (by decide)]
  have htm i : (twoModDiagram p).rowLen i = ([5, 4, 3, 3, 2, 2].getD i 0 + 1) / 2 := by
    rw [rowLen_twoModDiagram, hrow, twoModRowLen_def]
  refine ⟨p, by decide, ?_, ?_, ?_, ?_⟩
  · rw [YoungDiagram.rowLens, colLen_zero_twoModDiagram, show p.parts.card = 6 by decide,
      funext htm]; decide
  · simp only [htm, twoModEntry_def, YoungDiagram.mem_iff_lt_rowLen, hrow]; decide
  · have hcol : (YoungDiagram.ofPartition p).transpose.rowLen =
        fun j ↦ (p.parts.filter (j < ·)).card :=
      funext fun j ↦ by rw [YoungDiagram.rowLen_transpose, YoungDiagram.colLen_ofPartition]
    rw [p.conjugate_parts, YoungDiagram.rowLens, YoungDiagram.colLen_transpose, hrow 0,
      List.getD_cons_zero, hcol]; decide
  · exact le_antisymm (Nat.le_of_not_lt fun h ↦ absurd (Nat.Partition.le_durfee_iff.mp h)
      (by decide)) (Nat.Partition.le_durfee_iff.mpr (by decide))

/-! ### Bijection Between $\mathcal{A}_\omega(n)$ and $\mathcal{A}_{\omega,2}(n)$ -/

private lemma count_bind_consec (pairs : Multiset ℕ) (a : ℕ) :
    (pairs.bind consecPairParts).count (a + 1) = pairs.count a + pairs.count (a + 1) := by
  have h1 (b : ℕ) : (consecPairParts b).count (a + 1) =
      (if a = b then 1 else 0) + (if a + 1 = b then 1 else 0) := by
    rcases b with _ | b
    · rcases a with _ | a <;> simp [consecPairParts_zero]
    · rw [consecPairParts_of_pos b.succ_pos]
      change ((b + 1) ::ₘ ({b + 2} : Multiset ℕ)).count (a + 1) = _
      rw [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega
  induction pairs using Multiset.induction_on with | empty => simp | cons b s ih =>
    simp only [Multiset.cons_bind, Multiset.count_add, h1 b, ih, Multiset.count_cons]
    split_ifs <;> omega
private lemma consecPairParts_bind_inj :
    Function.Injective (fun pairs : Multiset ℕ ↦ pairs.bind consecPairParts) := by
  intro p₁ p₂ h; let B := p₁.sum + p₂.sum + 1
  have hz c (hc : B ≤ c) : p₁.count c = 0 ∧ p₂.count c = 0 :=
    ⟨Multiset.count_eq_zero.mpr fun hm ↦ by have := Multiset.le_sum_of_mem hm; omega,
     Multiset.count_eq_zero.mpr fun hm ↦ by have := Multiset.le_sum_of_mem hm; omega⟩
  have hstep (d : ℕ) : p₁.count (B - d) = p₂.count (B - d) := by
    induction d with
    | zero => simpa using (hz B le_rfl).1.trans (hz B le_rfl).2.symm
    | succ d ih =>
      by_cases hd : d < B
      · have hc := congrArg (Multiset.count (B - d)) h
        rw [show B - d = B - (d + 1) + 1 by omega] at hc ih
        rw [count_bind_consec, count_bind_consec] at hc; omega
      · rwa [show B - (d + 1) = B - d by omega]
  exact Multiset.ext.mpr fun a ↦ if ha : a ≤ B then
    by simpa [show B - (B - a) = a by omega] using hstep (B - a)
  else (hz a (by omega)).1.trans (hz a (by omega)).2.symm
private lemma largestPart_bind_consec {n : ℕ} (F : aOmegaTwoSet n) {μ : n.Partition}
    (hμ : μ.parts = F.1.firstRow ::ₘ F.1.rest.parts.bind (fun x ↦ consecPairParts (x / 2))) :
    μ.largestPart = F.1.firstRow :=
  (Nat.Partition.largestPart_eq_iff (mem_aOmegaTwoSet.mp F.2)).mpr
    ⟨hμ ▸ Multiset.mem_cons_self _ _, fun y hy ↦ (Multiset.mem_cons.mp (hμ ▸ hy)).elim (·.le)
      fun hy' ↦ by
        obtain ⟨x, hx, hyx⟩ := Multiset.mem_bind.mp hy'; have := F.1.rest_bound x hx
        rcases Nat.eq_zero_or_pos (x / 2) with h0 | ha
        · simp only [h0, consecPairParts_zero, Multiset.mem_singleton] at hyx; omega
        · rw [consecPairParts_of_pos ha] at hyx
          rcases Multiset.mem_cons.mp hyx with rfl | hy2 <;>
            [omega; (rw [Multiset.mem_singleton.mp hy2]; omega)]⟩
private lemma sum_consec_div_two {n : ℕ} (F : OddFerrersDiagram n) :
    (F.rest.parts.map fun x ↦ (consecPairParts (x / 2)).sum) = F.rest.parts :=
  (Multiset.map_congr rfl (g := id) fun x hx ↦ by
    obtain ⟨a, rfl⟩ := F.rest_odd x hx; rw [sum_consecPairParts, id]; omega).trans
    (Multiset.map_id' _)

/-- Explicit combinatorial equivalence $\mathcal{A}_\omega(n) \simeq \mathcal{A}_{\omega,2}(n)$
sending $\mu \in \mathcal{A}_\omega(n)$ to $(\mu_1, \lambda)$ where $\lambda$ merges the remaining
consecutive pairs into odd parts. -/
noncomputable def aOmegaEquivAOmegaTwo (n : ℕ) : aOmegaSet n ≃ aOmegaTwoSet n where
  toFun p :=
    let pairs := (mem_aOmegaSet_iff_exists_pairs.mp p.2).2.choose
    let hpairs := (mem_aOmegaSet_iff_exists_pairs.mp p.2).2.choose_spec
    ⟨⟨p.1.largestPart, ⟨pairs.map (2 * · + 1),
        fun hx ↦ by obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hx; omega,
        by have hp := p.1.parts_sum
           rw [hpairs, Multiset.sum_cons, Multiset.sum_bind] at hp
           rw [show (Multiset.map (fun x ↦ (consecPairParts x).sum) pairs) =
             pairs.map (2 * · + 1) from Multiset.map_congr rfl fun a _ ↦
               sum_consecPairParts a] at hp
           have := p.1.largestPart_le; omega⟩,
      p.1.largestPart_le, fun _ hx ↦ let ⟨a, _, e⟩ := Multiset.mem_map.mp hx; ⟨a, e.symm⟩,
      fun _ hx ↦ by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
        have hmem : a + 1 ∈ p.1.parts := hpairs ▸ Multiset.mem_cons_of_mem
          (Multiset.mem_bind.mpr ⟨a, ha, by
            rcases Nat.eq_zero_or_pos a with rfl | h
            · simp
            · rw [consecPairParts_of_pos h]; simp⟩)
        have := p.1.le_largestPart_of_mem hmem; omega⟩,
     mem_aOmegaTwoSet.mpr (p.1.largestPart_pos (mem_aOmegaSet_iff_exists_pairs.mp p.2).1)⟩
  invFun F :=
    ⟨⟨F.1.firstRow ::ₘ F.1.rest.parts.bind (fun x ↦ consecPairParts (x / 2)),
      fun hy ↦ (Multiset.mem_cons.mp hy).elim (fun h ↦ h ▸ mem_aOmegaTwoSet.mp F.2)
        fun hy' ↦ pos_of_mem_consecPairParts (Multiset.mem_bind.mp hy').choose_spec.2,
      by rw [Multiset.sum_cons, Multiset.sum_bind, sum_consec_div_two,
        F.1.firstRow_add_sum_rest]⟩,
     mem_aOmegaSet_iff_exists_pairs.mpr ⟨lt_of_lt_of_le (mem_aOmegaTwoSet.mp F.2) F.1.firstRow_le,
       F.1.rest.parts.map (· / 2), by
         change F.1.firstRow ::ₘ _ = _; rw [largestPart_bind_consec F rfl, Multiset.bind_map]⟩⟩
  left_inv p := by
    let pairs := (mem_aOmegaSet_iff_exists_pairs.mp p.2).2.choose
    refine Subtype.ext <| Nat.Partition.ext ?_
    change p.1.largestPart ::ₘ (pairs.map (2 * · + 1)).bind (fun x ↦ consecPairParts (x / 2)) = _
    rw [Multiset.bind_map, (mem_aOmegaSet_iff_exists_pairs.mp p.2).2.choose_spec]; congr 1
    exact congrArg (Multiset.bind pairs) (funext fun a ↦ congrArg consecPairParts (by omega))
  right_inv F := by
    let p : aOmegaSet n := ⟨⟨F.1.firstRow ::ₘ F.1.rest.parts.bind (fun x ↦
      consecPairParts (x / 2)),
        fun hy ↦ (Multiset.mem_cons.mp hy).elim (fun h ↦ h ▸ mem_aOmegaTwoSet.mp F.2)
          fun hy' ↦ pos_of_mem_consecPairParts (Multiset.mem_bind.mp hy').choose_spec.2,
        by rw [Multiset.sum_cons, Multiset.sum_bind, sum_consec_div_two,
          F.1.firstRow_add_sum_rest]⟩,
      mem_aOmegaSet_iff_exists_pairs.mpr ⟨lt_of_lt_of_le (mem_aOmegaTwoSet.mp F.2)
        F.1.firstRow_le,
        F.1.rest.parts.map (· / 2), by
          change F.1.firstRow ::ₘ _ = _; rw [largestPart_bind_consec F rfl, Multiset.bind_map]⟩⟩
    have hlp : p.1.largestPart = F.1.firstRow := largestPart_bind_consec F rfl
    have hp : (mem_aOmegaSet_iff_exists_pairs.mp p.2).2.choose =
        F.1.rest.parts.map (· / 2) := consecPairParts_bind_inj <| by
      have h1 := (mem_aOmegaSet_iff_exists_pairs.mp p.2).2.choose_spec
      have h2 := congrArg (·.erase F.1.firstRow) h1
      change (F.1.firstRow ::ₘ _).erase F.1.firstRow =
        (p.1.largestPart ::ₘ _).erase F.1.firstRow at h2
      have h3 : (p.1.largestPart ::ₘ
          (mem_aOmegaSet_iff_exists_pairs.mp p.2).2.choose.bind consecPairParts).erase
            F.1.firstRow =
          (mem_aOmegaSet_iff_exists_pairs.mp p.2).2.choose.bind consecPairParts := by
        rw [← hlp, Multiset.erase_cons_head]
      rw [Multiset.erase_cons_head, h3] at h2
      dsimp only
      rw [Multiset.bind_map]
      exact h2.symm
    refine Subtype.ext (OddFerrersDiagram.ext hlp ?_)
    change Multiset.map (2 * · + 1) _ = _; rw [hp, Multiset.map_map]
    exact (Multiset.map_congr rfl (g := id) fun x hx ↦ by
      obtain ⟨a, rfl⟩ := F.1.rest_odd x hx; dsimp; omega).trans (Multiset.map_id' _)

@[simp] theorem parts_aOmegaEquivAOmegaTwo_symm {n : ℕ} (F : aOmegaTwoSet n) :
    ((aOmegaEquivAOmegaTwo n).symm F).1.parts =
      F.1.firstRow ::ₘ F.1.rest.parts.bind (fun x ↦ consecPairParts (x / 2)) := by
  simp [aOmegaEquivAOmegaTwo]

@[simp] theorem firstRow_aOmegaEquivAOmegaTwo {n : ℕ} (p : aOmegaSet n) :
    (aOmegaEquivAOmegaTwo n p).1.firstRow = p.1.largestPart := by
  simp [aOmegaEquivAOmegaTwo]

/-- Under `aOmegaEquivAOmegaTwo n`, the number of parts of `p ∈ aOmegaSet n` equals the number of
rows of `aOmegaEquivAOmegaTwo n p` plus the number of its rows containing at least a `2`. -/
theorem card_parts_eq_numRows_add_numRowsWithTwo {n : ℕ} (p : aOmegaSet n) :
    p.1.parts.card =
      (aOmegaEquivAOmegaTwo n p).1.numRows + (aOmegaEquivAOmegaTwo n p).1.numRowsWithTwo := by
  set F := aOmegaEquivAOmegaTwo n p
  conv_lhs => rw [← (aOmegaEquivAOmegaTwo n).symm_apply_apply p]
  rw [parts_aOmegaEquivAOmegaTwo_symm, Multiset.card_cons, Multiset.card_bind, F.1.numRows_def,
    F.1.numRowsWithTwo_def]; dsimp only [Function.comp_def]
  have hc : (F.1.rest.parts.map fun x ↦ (consecPairParts (x / 2)).card) =
      F.1.rest.parts.map fun x ↦ if 1 < x then 2 else 1 := Multiset.map_congr rfl fun x hx ↦ by
    obtain ⟨a, rfl⟩ := F.1.rest_odd x hx; rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [consecPairParts_zero]
    · rw [show (2 * a + 1) / 2 = a by omega, consecPairParts_of_pos ha]; simp; omega
  have hs : (F.1.rest.parts.map fun x ↦ if 1 < x then 2 else 1).sum =
      F.1.rest.parts.card + (F.1.rest.parts.filter (1 < ·)).card := by
    induction F.1.rest.parts using Multiset.induction_on with
    | empty => simp | cons x s ih => by_cases hx : 1 < x <;> simp [hx, ih] <;> omega
  rw [hc, hs]; omega

/-- Equal cardinality $a_\omega(n) = a_{\omega,2}(n)$ for every `n : ℕ`. -/
theorem aOmegaCount_eq_aOmegaTwoCount (n : ℕ) : aOmegaCount n = aOmegaTwoCount n := by
  rw [aOmegaCount_def, aOmegaTwoCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (aOmegaEquivAOmegaTwo n)

/-- Analytic bivariate relation
$A_\omega(z; q) = A_{\omega,2}(z^2; q) \cdot \frac{1 - z^2 q}{z(1 - z q)}$ whenever `z ≠ 0`,
`1 - z * q ≠ 0`, and `1 - z ^ 2 * q ≠ 0`. -/
theorem aOmegaBivarSeries_eq_aOmegaTwoBivarSeries_mul {z q : ℂ} (hz : z ≠ 0)
    (hzq : 1 - z * q ≠ 0) (hz2q : 1 - z ^ 2 * q ≠ 0) :
    aOmegaBivarSeries z q =
      aOmegaTwoBivarSeries (z ^ 2) q * ((1 - z ^ 2 * q) / (z * (1 - z * q))) := by
  rw [aOmegaBivarSeries_def, aOmegaTwoBivarSeries_def, ← tsum_mul_right]
  refine tsum_congr fun k ↦ ?_
  rw [show qPochhammer (z ^ 2 * q) (q ^ 2) (k + 1) = (1 - z ^ 2 * q) *
    qPochhammer (z ^ 2 * q ^ 3) (q ^ 2) k by rw [qPochhammer_succ_left]; ring_nf]
  by_cases hP : qPochhammer (z ^ 2 * q ^ 3) (q ^ 2) k = 0 <;>
    [simp [hP]; field_simp [hz, hzq, hz2q, hP]]

/-! ### Uniform $q$-Pochhammer Bounds and Analytic $q$-Difference Uniqueness -/

private lemma nsq_lt1 {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; nlinarith [norm_nonneg q]
/-- Internal helper `one_sub_ne0` for Section 3 $\omega$-series identities. -/
theorem one_sub_ne0 {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := fun h ↦ by
  have : w = 1 := by linear_combination -h
  rw [this, norm_one] at hw; exact lt_irrefl 1 hw
/-- Internal helper `norm_mpow_le` for Section 3 $\omega$-series identities. -/
theorem norm_mpow_le {w z q : ℂ} (hq : ‖q‖ < 1) (hw : ‖w‖ ≤ ‖z‖) {r : ℕ} (hr : 1 ≤ r) :
    ‖w * q ^ r‖ ≤ ‖z * q‖ := by
  rw [show r = 1 + (r - 1) by omega, pow_add, pow_one, ← mul_assoc, norm_mul, norm_mul, norm_pow]
  exact (mul_le_mul (mulLeR hw (norm_nonneg q)) (pow_le_one₀ (norm_nonneg q) hq.le)
    (by positivity) (by positivity)).trans_eq (by rw [mul_one, ← norm_mul])
private lemma one_sub_qpow_ne0 {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) : 1 - q ^ k ≠ 0 :=
  one_sub_ne0 <| by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
/-- Internal helper `qPInf_pos` for Section 3 $\omega$-series identities. -/
theorem qPInf_pos {r s : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) (hs₀ : 0 ≤ s) (hs : s < 1) :
    0 < qPochhammerInf r s :=
  lt_of_le_of_ne (ge_of_tendsto (tendsto_qPochhammer (by rwa [Real.norm_of_nonneg hs₀]) r)
      (Eventually.of_forall fun m ↦ (qPochhammer_pos hr hs₀ hs.le m).le))
    (qPochhammerInf_ne_zero_of_norm_lt_one (by rwa [Real.norm_of_nonneg hs₀])
      (by rwa [Real.norm_of_nonneg hr₀])).symm
private lemma qP_odd_ne0 {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) : qPochhammer q (q ^ 2) m ≠ 0 :=
  qPochhammer_ne_zero_iff.mpr fun j _ heq ↦ by
    have ht : ‖q * (q ^ 2) ^ j‖ < 1 := by
      rw [show q * (q ^ 2) ^ j = q ^ (2 * j + 1) by ring, norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [heq, norm_one] at ht; exact lt_irrefl 1 ht
/-- Internal helper `qP_mul_pow_ne0` for Section 3 $\omega$-series identities. -/
theorem qP_mul_pow_ne0 {z q : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) {r : ℕ} (hr : 1 ≤ r)
    (m : ℕ) : qPochhammer (z * q ^ r) q m ≠ 0 := qPochhammer_ne_zero_iff.mpr fun j _ heq ↦ by
  have ht : ‖z * q ^ r * q ^ j‖ < 1 := by
    rw [mul_assoc, ← pow_add]; exact (norm_mpow_le hq le_rfl (by omega)).trans_lt hzq
  rw [heq, norm_one] at ht; exact lt_irrefl 1 ht
/-- Internal helper `qP_real_ge_inf` for Section 3 $\omega$-series identities. -/
theorem qP_real_ge_inf {r a Q : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) (hQ₀ : 0 ≤ Q) (hQ : Q < 1)
    (ha : a ≤ r) (m : ℕ) : qPochhammerInf r Q ≤ qPochhammer a Q m := by
  have hanti : Antitone (qPochhammer r Q) := antitone_nat_of_succ_le fun k ↦ by
    rw [qPochhammer_succ]; have := (qPochhammer_pos hr hQ₀ hQ.le k).le
    nlinarith [mul_nonneg hr₀ (pow_nonneg hQ₀ k)]
  refine (le_of_tendsto (tendsto_qPochhammer (by rwa [Real.norm_of_nonneg hQ₀]) r)
    (eventually_atTop.mpr ⟨m, fun _ hmn ↦ hanti hmn⟩)).trans ?_
  rw [qPochhammer_def, qPochhammer_def]
  exact prod_le_prod₀ (fun j _ ↦ by nlinarith [pow_le_one₀ hQ₀ hQ.le (n := j)])
    (fun j _ ↦ by nlinarith [mulLeR ha (pow_nonneg hQ₀ j)])
/-- Internal helper `norm_qP_ge_inf` for Section 3 $\omega$-series identities. -/
theorem norm_qP_ge_inf {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) {Q : ℂ} (hQ : ‖Q‖ < 1) {a : ℂ}
    (ha : ‖a‖ ≤ r) (m : ℕ) :
    0 < qPochhammerInf r ‖Q‖ ∧ qPochhammerInf r ‖Q‖ ≤ ‖qPochhammer a Q m‖ :=
  ⟨qPInf_pos hr₀ hr (norm_nonneg Q) hQ, (qP_real_ge_inf hr₀ hr (norm_nonneg Q) hQ le_rfl m).trans
    (by
      rw [qPochhammer_def, qPochhammer_def, norm_prod]
      refine prod_le_prod₀ (fun j _ ↦ by nlinarith [pow_le_one₀ (norm_nonneg Q) hQ.le (n := j)])
        fun j _ ↦ ?_
      have h1 : ‖a * Q ^ j‖ ≤ r * ‖Q‖ ^ j := by
        rw [norm_mul, norm_pow]; exact mulLeR ha (pow_nonneg (norm_nonneg Q) j)
      linarith [show (1 : ℝ) - ‖a * Q ^ j‖ ≤ ‖(1 : ℂ) - a * Q ^ j‖ by
        simpa using norm_sub_norm_le (1 : ℂ) (a * Q ^ j)])⟩
private lemma sum_norm_tsum_le {f : ℕ → ℂ} {A r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1)
    (hf : ∀ k : ℕ, ‖f k‖ ≤ A * r ^ k) :
    Summable (fun k : ℕ ↦ ‖f k‖) ∧ ‖∑' k : ℕ, f k‖ ≤ A / (1 - r) := by
  have hg := (summable_geometric_of_lt_one hr₀ hr).mul_left A
  have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf hg
  exact ⟨hs, (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hf hg).trans_eq <| by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr, div_eq_mul_inv])⟩
private lemma bound_aOmegaTwoBivar {z w q : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1)
    (hw : ‖w‖ ≤ ‖z‖) :
    (Summable fun k : ℕ ↦ ‖w * q ^ (k + 1) / qPochhammer (w * q) (q ^ 2) (k + 1)‖) ∧
      ‖aOmegaTwoBivarSeries w q‖ ≤
        (‖q‖ / (qPochhammerInf ‖z * q‖ ‖q ^ 2‖ * (1 - ‖q‖))) * ‖w‖ := by
  obtain ⟨hc, _⟩ := norm_qP_ge_inf (norm_nonneg _) hzq (nsq_lt1 hq) le_rfl 0
  obtain ⟨hs, hle⟩ := sum_norm_tsum_le
    (f := fun k : ℕ ↦ w * q ^ (k + 1) / qPochhammer (w * q) (q ^ 2) (k + 1))
    (A := ‖w‖ * ‖q‖ / qPochhammerInf ‖z * q‖ ‖q ^ 2‖) (norm_nonneg q) hq fun k ↦ by
      rw [norm_div, pow_succ', ← mul_assoc, norm_mul, norm_mul, norm_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) hc (norm_qP_ge_inf (norm_nonneg _) hzq
        (nsq_lt1 hq) (by simpa using norm_mpow_le hq hw le_rfl) (k + 1)).2
  exact ⟨hs, by rw [aOmegaTwoBivarSeries_def]; exact hle.trans_eq (by rw [div_div]; ring)⟩
private lemma bound_aOmegaTwoTildeBivar {z w q : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1)
    (hw : ‖w‖ ≤ ‖z‖) :
    (Summable fun k : ℕ ↦ ‖w ^ (k + 1) * q ^ (k + 1) / qPochhammer q (q ^ 2) (k + 1)‖) ∧
      ‖aOmegaTwoTildeBivarSeries w q‖ ≤
        (‖q‖ / (qPochhammerInf ‖q‖ ‖q ^ 2‖ * (1 - ‖z * q‖))) * ‖w‖ := by
  obtain ⟨hc, _⟩ := norm_qP_ge_inf (norm_nonneg _) hq (nsq_lt1 hq) le_rfl 0
  have hwq : ‖w * q‖ ≤ ‖z * q‖ := by simpa using norm_mpow_le hq hw le_rfl
  obtain ⟨hs, hle⟩ := sum_norm_tsum_le
    (f := fun k : ℕ ↦ w ^ (k + 1) * q ^ (k + 1) / qPochhammer q (q ^ 2) (k + 1))
    (A := ‖w‖ * ‖q‖ / qPochhammerInf ‖q‖ ‖q ^ 2‖) (norm_nonneg (z * q)) hzq fun k ↦ by
      rw [norm_div, div_mul_eq_mul_div]
      refine (div_le_div_of_nonneg_right (by
        rw [← mul_pow, pow_succ', norm_mul, norm_mul, norm_pow]
        exact mulLeL (pow_le_pow_left₀ (norm_nonneg _) hwq k) (by positivity))
        (norm_nonneg _)).trans <| div_le_div_of_nonneg_left (by positivity) hc
          (norm_qP_ge_inf (norm_nonneg _) hq (nsq_lt1 hq) le_rfl (k + 1)).2
  exact ⟨hs, by rw [aOmegaTwoTildeBivarSeries_def]; exact hle.trans_eq (by rw [div_div]; ring)⟩
private lemma bound_bOmegaBivar {z w q : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1)
    (hw : ‖w‖ ≤ ‖z‖) :
    (Summable fun k : ℕ ↦ ‖w * q ^ (k + 1) / (qPochhammer (w * q ^ (k + 1)) q (k + 2) *
        qPochhammerInf (w * q ^ (2 * (k + 1) + 2)) (q ^ 2))‖) ∧
      ‖bOmegaBivarSeries w q‖ ≤
        (‖q‖ / (qPochhammerInf ‖z * q‖ ‖q‖ * qPochhammerInf ‖z * q‖ ‖q ^ 2‖ * (1 - ‖q‖))) *
          ‖w‖ := by
  obtain ⟨hc₁, _⟩ := norm_qP_ge_inf (norm_nonneg _) hzq hq le_rfl 0
  obtain ⟨hc₂, _⟩ := norm_qP_ge_inf (norm_nonneg _) hzq (nsq_lt1 hq) le_rfl 0
  obtain ⟨hs, hle⟩ := sum_norm_tsum_le
    (f := fun k : ℕ ↦ w * q ^ (k + 1) / (qPochhammer (w * q ^ (k + 1)) q (k + 2) *
      qPochhammerInf (w * q ^ (2 * (k + 1) + 2)) (q ^ 2)))
    (A := ‖w‖ * ‖q‖ / (qPochhammerInf ‖z * q‖ ‖q‖ * qPochhammerInf ‖z * q‖ ‖q ^ 2‖))
    (norm_nonneg q) hq fun k ↦ by
      have hd₁ := (norm_qP_ge_inf (norm_nonneg _) hzq hq
        (norm_mpow_le hq hw (by omega : 1 ≤ k + 1)) (k + 2)).2
      have hd₂ := ge_of_tendsto (tendsto_qPochhammer (nsq_lt1 hq) _).norm
        (Eventually.of_forall fun m ↦ (norm_qP_ge_inf (norm_nonneg _) hzq (nsq_lt1 hq)
          (norm_mpow_le hq hw (by omega : 1 ≤ 2 * (k + 1) + 2)) m).2)
      rw [norm_div, norm_mul w (q ^ (k + 1)), norm_pow, pow_succ' ‖q‖ k, norm_mul,
        div_mul_eq_mul_div, show ‖w‖ * ‖q‖ * ‖q‖ ^ k = ‖w‖ * (‖q‖ * ‖q‖ ^ k) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hc₁ hc₂)
        (mul_le_mul hd₁ hd₂ hc₂.le (norm_nonneg _))
  exact ⟨hs, by rw [bOmegaBivarSeries_def]; exact hle.trans_eq (by rw [div_div]; ring)⟩
private lemma func_eq_aOmegaTwo {z q : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    q * (1 - z * q) * aOmegaTwoBivarSeries z q =
      z * q ^ 2 + aOmegaTwoBivarSeries (z * q ^ 2) q := by
  have hs := (bound_aOmegaTwoBivar hq hzq le_rfl).1.of_norm; have hne := one_sub_ne0 hzq
  rw [aOmegaTwoBivarSeries_def, hs.tsum_eq_zero_add, mul_add, ← tsum_mul_left,
    show q * (1 - z * q) * (z * q ^ (0 + 1) / qPochhammer (z * q) (q ^ 2) (0 + 1)) = z * q ^ 2 by
      rw [zero_add, pow_one, qPochhammer_one, mul_assoc q, mul_div_cancel₀ _ hne]; ring,
    aOmegaTwoBivarSeries_def]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [show qPochhammer (z * q) (q ^ 2) (k + 1 + 1) = (1 - z * q) *
      qPochhammer (z * q ^ 2 * q) (q ^ 2) (k + 1) by rw [qPochhammer_succ_left]; ring_nf,
    ← mul_div_assoc, show q * (1 - z * q) * (z * q ^ (k + 1 + 1)) =
      (1 - z * q) * (z * q ^ 2 * q ^ (k + 1)) by ring, mul_div_mul_left _ _ hne]
private lemma func_eq_aOmegaTwoTilde {z q : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    q * (1 - z * q) * aOmegaTwoTildeBivarSeries z q =
      z * q ^ 2 + aOmegaTwoTildeBivarSeries (z * q ^ 2) q := by
  have hzq2 : ‖z * q ^ 2 * q‖ < 1 := (show z * q ^ 2 * q = z * q ^ 3 by ring) ▸
    (norm_mpow_le hq le_rfl (by omega : 1 ≤ 3)).trans_lt hzq
  have hs₁ := (bound_aOmegaTwoTildeBivar hq hzq le_rfl).1.of_norm
  have hs₂ := (bound_aOmegaTwoTildeBivar hq hzq2 le_rfl).1.of_norm
  have hdiff : q * aOmegaTwoTildeBivarSeries z q - aOmegaTwoTildeBivarSeries (z * q ^ 2) q =
      ∑' k : ℕ, z ^ (k + 1) * q ^ (k + 2) / qPochhammer q (q ^ 2) k := by
    rw [aOmegaTwoTildeBivarSeries_def, aOmegaTwoTildeBivarSeries_def, ← tsum_mul_left,
      ← (hs₁.mul_left q).tsum_sub hs₂]
    refine tsum_congr fun k ↦ ?_
    rw [qPochhammer_succ, show q * (q ^ 2) ^ k = q ^ (2 * k + 1) by ring,
      show (z * q ^ 2) ^ (k + 1) * q ^ (k + 1) = z ^ (k + 1) * q ^ (k + 2) * q ^ (2 * k + 1) by
        ring]
    field_simp [one_sub_qpow_ne0 hq (by omega : 1 ≤ 2 * k + 1), qP_odd_ne0 hq k]; ring
  have hs_rhs : Summable fun k : ℕ ↦ z ^ (k + 1) * q ^ (k + 2) / qPochhammer q (q ^ 2) k :=
    (summable_nat_add_iff 1).mp ((hs₁.mul_left (z * q ^ 2)).congr fun _ ↦ by ring)
  rw [hs_rhs.tsum_eq_zero_add, show z ^ (0 + 1) * q ^ (0 + 2) / qPochhammer q (q ^ 2) 0 =
      z * q ^ 2 by simp [qPochhammer_zero],
    show (∑' k : ℕ, z ^ (k + 1 + 1) * q ^ (k + 1 + 2) / qPochhammer q (q ^ 2) (k + 1)) =
      z * q ^ 2 * aOmegaTwoTildeBivarSeries z q by
      rw [aOmegaTwoTildeBivarSeries_def, ← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring]
    at hdiff
  linear_combination hdiff
private lemma func_eq_bOmega {z q : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    q * (1 - z * q) * bOmegaBivarSeries z q = z * q ^ 2 + bOmegaBivarSeries (z * q ^ 2) q := by
  have hq2 := nsq_lt1 hq
  have hlt r (hr : 1 ≤ r) : ‖z * q ^ r‖ < 1 := (norm_mpow_le hq le_rfl hr).trans_lt hzq
  have hzq2 : ‖z * q ^ 2 * q‖ < 1 := (show z * q ^ 2 * q = z * q ^ 3 by ring) ▸ hlt 3 (by omega)
  let u : ℂ → ℕ → ℂ := fun w k ↦ w * q ^ (k + 1) / (qPochhammer (w * q ^ (k + 1)) q (k + 2) *
    qPochhammerInf (w * q ^ (2 * (k + 1) + 2)) (q ^ 2))
  let V : ℕ → ℂ := fun m ↦ 1 / (qPochhammer (z * q ^ (m + 2)) q m *
    qPochhammerInf (z * q ^ (2 * m + 2)) (q ^ 2))
  have hu_sh k : u (z * q ^ 2) k = q * (1 - z * q ^ (k + 2)) * u z (k + 1) := by
    dsimp only [u]; rw [show qPochhammer (z * q ^ (k + 1 + 1)) q (k + 1 + 2) =
        (1 - z * q ^ (k + 2)) * qPochhammer (z * q ^ 2 * q ^ (k + 1)) q (k + 2) by
          rw [qPochhammer_succ_left]; ring_nf,
      show z * q ^ 2 * q ^ (2 * (k + 1) + 2) = z * q ^ (2 * (k + 1 + 1) + 2) by ring,
      ← mul_div_assoc, mul_assoc (1 - z * q ^ (k + 2)),
      show q * (1 - z * q ^ (k + 2)) * (z * q ^ (k + 1 + 1)) =
        (1 - z * q ^ (k + 2)) * (z * q ^ 2 * q ^ (k + 1)) by ring,
      mul_div_mul_left _ _ (one_sub_ne0 (hlt (k + 2) (by omega)))]
  have hsh m : qPochhammerInf (z * q ^ (2 * m + 2)) (q ^ 2) =
      (1 - z * q ^ (2 * m + 2)) * qPochhammerInf (z * q ^ (2 * m + 4)) (q ^ 2) := by
    rw [qPochhammerInf_eq_mul_shift hq2]; ring_nf
  have htele k : V k - V (k + 1) = (1 - q ^ (k + 1)) * u z (k + 1) := by
    have hI := qPochhammerInf_ne_zero_of_norm_lt_one hq2 (hlt (2 * (k + 1 + 1) + 2) (by omega))
    have hs1 := hsh k; have hs2 := hsh (k + 1)
    rw [show 2 * (k + 1) + 4 = 2 * (k + 1 + 1) + 2 by omega] at hs2
    rw [show 2 * k + 4 = 2 * (k + 1) + 2 by omega] at hs1
    let D := qPochhammer (z * q ^ (k + 1 + 1)) q (k + 1 + 2) *
      qPochhammerInf (z * q ^ (2 * (k + 1 + 1) + 2)) (q ^ 2)
    have hV1 : V k = (1 - z * q ^ (2 * k + 3)) / D := by
      dsimp only [V, D]; rw [hs1, hs2, show 2 * (k + 1) + 2 = 2 * k + 4 by omega,
        show qPochhammer (z * q ^ (k + 1 + 1)) q (k + 1 + 2) = qPochhammer (z * q ^ (k + 2)) q k *
          (1 - z * q ^ (2 * k + 2)) * (1 - z * q ^ (2 * k + 3)) * (1 - z * q ^ (2 * k + 4)) by
          rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega, qPochhammer_succ,
            qPochhammer_succ, qPochhammer_succ]; ring]
      field_simp [qP_mul_pow_ne0 hq hzq (r := k + 2) (by omega) k,
        one_sub_ne0 (hlt (2 * k + 2) (by omega)), one_sub_ne0 (hlt (2 * k + 3) (by omega)),
        one_sub_ne0 (hlt (2 * k + 4) (by omega)), hI]
    have hV2 : V (k + 1) = (1 - z * q ^ (k + 2)) / D := by
      dsimp only [V, D]; rw [hs2, show 2 * (k + 1) + 2 = 2 * k + 4 by omega,
        show qPochhammer (z * q ^ (k + 1 + 1)) q (k + 1 + 2) = (1 - z * q ^ (k + 2)) *
          qPochhammer (z * q ^ (k + 1 + 2)) q (k + 1) * (1 - z * q ^ (2 * k + 4)) by
          rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = (k + 1) + 1 + 1 by omega,
            qPochhammer_succ, qPochhammer_succ_left]; ring_nf]
      field_simp [qP_mul_pow_ne0 hq hzq (r := k + 1 + 2) (by omega) (k + 1),
        one_sub_ne0 (hlt (k + 2) (by omega)), one_sub_ne0 (hlt (2 * k + 4) (by omega)), hI]
    rw [hV1, hV2, ← sub_div]; dsimp only [u, D]
    rw [show (1 - z * q ^ (2 * k + 3)) - (1 - z * q ^ (k + 2)) =
      (1 - q ^ (k + 1)) * (z * q ^ (k + 1 + 1)) by ring, mul_div_assoc]
  have hV_lim : Tendsto V atTop (nhds 1) := by
    have h0 (r : ℂ) (hr : ‖r‖ < 1) : Tendsto (fun m : ℕ ↦ z * q ^ 2 * r ^ m) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr).const_mul (z * q ^ 2)
    have hw1 := (h0 q hq).congr (fun m ↦ by ring : ∀ m, _ = z * q ^ (m + 2))
    have hw2 := (h0 (q ^ 2) hq2).congr (fun m ↦ by ring : ∀ m, _ = z * q ^ (2 * m + 2))
    have hp : Tendsto (fun m : ℕ ↦ qPochhammer (z * q ^ (m + 2)) q m) atTop (nhds 1) := by
      rw [show (fun m : ℕ ↦ qPochhammer (z * q ^ (m + 2)) q m) = fun m ↦
          qPochhammerInf (z * q ^ (m + 2)) q / qPochhammerInf (z * q ^ (2 * m + 2)) q from
        funext fun m ↦
          eq_div_of_mul_eq (qPochhammerInf_ne_zero_of_norm_lt_one hq (hlt _ (by omega)))
          ((qPochhammerInf_eq_qPochhammer_mul hq (z * q ^ (m + 2)) m).trans (by ring_nf)).symm,
        show (1 : ℂ) = 1 / 1 by norm_num]
      exact (tendsto_qPochhammerInf_of_tendsto_zero hq hw1).div
        (tendsto_qPochhammerInf_of_tendsto_zero hq hw2) one_ne_zero
    rw [show (nhds (1 : ℂ)) = nhds (1 / (1 * 1)) by norm_num]
    exact tendsto_const_nhds.div (hp.mul (tendsto_qPochhammerInf_of_tendsto_zero hq2 hw2))
      (by norm_num)
  have hhasSum : HasSum (fun k : ℕ ↦ (1 - q ^ (k + 1)) * u z (k + 1)) (V 0 - 1) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · simp_rw [show ∀ N, (∑ k ∈ range N, (1 - q ^ (k + 1)) * u z (k + 1)) = V 0 - V N from
        fun N ↦ by rw [sum_congr rfl fun k _ ↦ (htele k).symm, sum_range_sub']]
      exact tendsto_const_nhds.sub hV_lim
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
          rw [norm_mul]; refine mulLeR ?_ (norm_nonneg _)
          have h1 := norm_sub_le (1 : ℂ) (q ^ (k + 1)); rw [norm_one, norm_pow] at h1
          linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := k + 1)])
        (((summable_nat_add_iff 1).mpr (bound_bOmegaBivar hq hzq le_rfl).1).mul_left 2)
  have hs_z := (bound_bOmegaBivar hq hzq le_rfl).1.of_norm
  have hu0 : q * (1 - z * q) * u z 0 = z * q ^ 2 * V 0 := by
    dsimp only [u, V]
    rw [qPochhammer_zero, one_mul, zero_add, pow_one, show (0 : ℕ) + 2 = 2 by rfl,
      qPochhammer_succ, qPochhammer_one, pow_one, show z * q * q = z * q ^ 2 by ring,
      show 2 * 1 + 2 = 4 by rfl, show z * q ^ (2 * 0 + 2) = z * q ^ 2 by ring, hsh 0,
      show z * q ^ (2 * 0 + 4) = z * q ^ 4 by ring, ← mul_div_assoc,
      mul_assoc (1 - z * q) (1 - z * q ^ 2), show q * (1 - z * q) * (z * q) =
        (1 - z * q) * (z * q ^ 2 * 1) by ring, mul_div_mul_left _ _ (one_sub_ne0 hzq),
      mul_div_assoc]
  have hs2 : Summable fun k : ℕ ↦ q * (1 - z * q ^ (k + 2)) * u z (k + 1) :=
    (funext fun k ↦ (hu_sh k).symm : _ = u (z * q ^ 2)) ▸
      (bound_bOmegaBivar hq hzq2 le_rfl).1.of_norm
  have hsub : q * (1 - z * q) * bOmegaBivarSeries z q - bOmegaBivarSeries (z * q ^ 2) q =
      z * q ^ 2 := by
    rw [bOmegaBivarSeries_def, bOmegaBivarSeries_def]
    change q * (1 - z * q) * (∑' k : ℕ, u z k) - ∑' k : ℕ, u (z * q ^ 2) k = _
    rw [hs_z.tsum_eq_zero_add, tsum_congr hu_sh, mul_add, hu0, ← tsum_mul_left, add_sub_assoc,
      ← (((summable_nat_add_iff 1).mpr hs_z).mul_left _).tsum_sub hs2,
      show (∑' k : ℕ, (q * (1 - z * q) * u z (k + 1) - q * (1 - z * q ^ (k + 2)) * u z (k + 1))) =
        ∑' k : ℕ, (-z * q ^ 2) * ((1 - q ^ (k + 1)) * u z (k + 1)) from
        tsum_congr fun _ ↦ by ring, tsum_mul_left, hhasSum.tsum_eq]; ring
  linear_combination hsub
private lemma eq_zero_of_q_diff {Δ : ℂ → ℂ} {z q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hzq : ‖z * q‖ < 1) (hrec : ∀ w : ℂ, ‖w‖ ≤ ‖z‖ → q * (1 - w * q) * Δ w = Δ (w * q ^ 2))
    (C : ℝ) (hbnd : ∀ w : ℂ, ‖w‖ ≤ ‖z‖ → ‖Δ w‖ ≤ C * ‖w‖) : Δ z = 0 := by
  have hw N : ‖z * (q ^ 2) ^ N‖ ≤ ‖z‖ := by
    rw [norm_mul, norm_pow]; exact mulLe1 (norm_nonneg z) (pow_le_one₀ (norm_nonneg _)
      (nsq_lt1 hq).le)
  have hit N : q ^ N * qPochhammer (z * q) (q ^ 2) N * Δ z = Δ (z * (q ^ 2) ^ N) := by
    induction N with | zero => simp [qPochhammer_zero] | succ N ih =>
      calc q ^ (N + 1) * qPochhammer (z * q) (q ^ 2) (N + 1) * Δ z
          = q * (1 - (z * (q ^ 2) ^ N) * q) * Δ (z * (q ^ 2) ^ N) := by
            rw [qPochhammer_succ, ← ih]; ring
        _ = Δ (z * (q ^ 2) ^ (N + 1)) := by simpa [pow_succ, mul_assoc] using hrec _ (hw N)
  have hle N : ‖qPochhammer (z * q) (q ^ 2) N‖ * ‖Δ z‖ ≤ C * ‖z‖ * ‖q‖ ^ N := by
    have h1 := congrArg norm (hit N); rw [norm_mul, norm_mul, norm_pow] at h1
    have h2 : ‖Δ (z * (q ^ 2) ^ N)‖ ≤ C * ‖z‖ * ‖q‖ ^ N * ‖q‖ ^ N :=
      (hbnd _ (hw N)).trans_eq (by rw [norm_mul, norm_pow, norm_pow]; ring)
    have := pow_pos (norm_pos_iff.mpr hq0) N; nlinarith
  have hqr : ‖(‖q‖ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
  have hle0 : ‖qPochhammerInf (z * q) (q ^ 2)‖ * ‖Δ z‖ ≤ 0 := le_of_tendsto_of_tendsto
    (((tendsto_qPochhammer (nsq_lt1 hq) (z * q)).norm).mul_const ‖Δ z‖)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqr).const_mul (C * ‖z‖))
    (Eventually.of_forall hle)
  exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle0 (norm_pos_iff.mpr
    (qPochhammerInf_ne_zero_of_norm_lt_one (nsq_lt1 hq) hzq))) (norm_nonneg _))
private lemma qDiff_pair_eq {H₁ H₂ : ℂ → ℂ → ℂ} {z q : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1)
    (h0 : H₁ z 0 = H₂ z 0)
    (hfe₁ : ∀ w, ‖w * q‖ < 1 → q * (1 - w * q) * H₁ w q = w * q ^ 2 + H₁ (w * q ^ 2) q)
    (hfe₂ : ∀ w, ‖w * q‖ < 1 → q * (1 - w * q) * H₂ w q = w * q ^ 2 + H₂ (w * q ^ 2) q)
    (C₁ C₂ : ℝ) (hb₁ : ∀ w, ‖w‖ ≤ ‖z‖ → ‖H₁ w q‖ ≤ C₁ * ‖w‖)
    (hb₂ : ∀ w, ‖w‖ ≤ ‖z‖ → ‖H₂ w q‖ ≤ C₂ * ‖w‖) : H₁ z q = H₂ z q := by
  by_cases hq0 : q = 0
  · subst hq0; exact h0
  · refine sub_eq_zero.mp <| eq_zero_of_q_diff (Δ := fun w ↦ H₁ w q - H₂ w q) hq0 hq hzq
      (fun w hw ↦ by
        have hwq : ‖w * q‖ < 1 := by simpa using (norm_mpow_le hq hw le_rfl).trans_lt hzq
        linear_combination hfe₁ w hwq - hfe₂ w hwq)
      (C₁ + C₂) fun w hw ↦ (norm_sub_le _ _).trans ((add_le_add (hb₁ w hw) (hb₂ w hw)).trans_eq
        (by ring))

/-- Analytic bivariate identity $B_\omega(z; q) = \widetilde{A}_{\omega,2}(z; q)$ for `‖q‖ < 1`
and `‖z * q‖ < 1`. -/
theorem bOmegaBivarSeries_eq_aOmegaTwoTildeBivarSeries {z q : ℂ} (hq : ‖q‖ < 1)
    (hzq : ‖z * q‖ < 1) : bOmegaBivarSeries z q = aOmegaTwoTildeBivarSeries z q :=
  qDiff_pair_eq hq hzq (by simp [bOmegaBivarSeries_def, aOmegaTwoTildeBivarSeries_def])
    (fun _ hw ↦ func_eq_bOmega hq hw) (fun _ hw ↦ func_eq_aOmegaTwoTilde hq hw) _ _
    (fun _ hw ↦ (bound_bOmegaBivar hq hzq hw).2)
    (fun _ hw ↦ (bound_aOmegaTwoTildeBivar hq hzq hw).2)

/-- Analytic bivariate identity $\widetilde{A}_{\omega,2}(z; q) = A_{\omega,2}(z; q)$ for
`‖q‖ < 1` and `‖z * q‖ < 1`. -/
theorem aOmegaTwoTildeBivarSeries_eq_aOmegaTwoBivarSeries {z q : ℂ} (hq : ‖q‖ < 1)
    (hzq : ‖z * q‖ < 1) : aOmegaTwoTildeBivarSeries z q = aOmegaTwoBivarSeries z q :=
  qDiff_pair_eq hq hzq (by simp [aOmegaTwoTildeBivarSeries_def, aOmegaTwoBivarSeries_def])
    (fun _ hw ↦ func_eq_aOmegaTwoTilde hq hw) (fun _ hw ↦ func_eq_aOmegaTwo hq hw) _ _
    (fun _ hw ↦ (bound_aOmegaTwoTildeBivar hq hzq hw).2)
    (fun _ hw ↦ (bound_aOmegaTwoBivar hq hzq hw).2)

/-- Analytic bivariate identity $B_\omega(z; q) = A_{\omega,2}(z; q)$ for `‖q‖ < 1` and
`‖z * q‖ < 1`. -/
theorem bOmegaBivarSeries_eq_aOmegaTwoBivarSeries {z q : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    bOmegaBivarSeries z q = aOmegaTwoBivarSeries z q :=
  (bOmegaBivarSeries_eq_aOmegaTwoTildeBivarSeries hq hzq).trans
    (aOmegaTwoTildeBivarSeries_eq_aOmegaTwoBivarSeries hq hzq)

/-- Univariate series identity $B_\omega(q) = A_\omega(q)$ for `‖q‖ < 1`. -/
theorem bOmegaSeries_eq_aOmegaSeries {q : ℂ} (hq : ‖q‖ < 1) :
    bOmegaSeries q = aOmegaSeries q := by
  rw [← bOmegaBivarSeries_one, ← aOmegaTwoBivarSeries_one]
  exact bOmegaBivarSeries_eq_aOmegaTwoBivarSeries hq (by simpa using hq)

private noncomputable def fineRemS (q : ℂ) (K : ℕ) : ℂ :=
  ∑' m : ℕ, q ^ ((2 * K + 1) * (K + m) + K + 1) / qPochhammer q (q ^ 2) (K + m + 1)
private lemma bound_fineRemS {q : ℂ} (hq : ‖q‖ < 1) (K : ℕ) :
    (Summable fun m : ℕ ↦
        ‖q ^ ((2 * K + 1) * (K + m) + K + 1) / qPochhammer q (q ^ 2) (K + m + 1)‖) ∧
      ‖fineRemS q K‖ ≤
        (‖q‖ ^ (2 * K * (K + 1) + 1) / qPochhammerInf ‖q‖ ‖q ^ 2‖) / (1 - ‖q‖) := by
  obtain ⟨hc, _⟩ := norm_qP_ge_inf (norm_nonneg q) hq (nsq_lt1 hq) le_rfl 0
  exact sum_norm_tsum_le (A := ‖q‖ ^ (2 * K * (K + 1) + 1) / qPochhammerInf ‖q‖ ‖q ^ 2‖)
    (norm_nonneg q) hq fun m ↦ by
      rw [norm_div, div_mul_eq_mul_div]
      refine (div_le_div_of_nonneg_right (by
        rw [norm_pow, show (2 * K + 1) * (K + m) + K + 1 =
            (2 * K * (K + 1) + 1) + (2 * K + 1) * m by ring, pow_add]
        exact mulLeL (pow_le_pow_of_le_one (norm_nonneg q) hq.le
          (Nat.le_mul_of_pos_left m (by omega))) (by positivity)) (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) hc
          (norm_qP_ge_inf (norm_nonneg q) hq (nsq_lt1 hq) le_rfl (K + m + 1)).2)
private lemma fineRemS_step {q : ℂ} (hq : ‖q‖ < 1) (K : ℕ) :
    (1 - q ^ (2 * K + 1)) * fineRemS q K - fineRemS q (K + 1) =
      q ^ (2 * K * (K + 1) + 1) / qPochhammer q (q ^ 2) (K + 1) := by
  let f : ℕ → ℂ := fun m ↦ q ^ ((2 * K + 1) * (K + m) + K + 1) / qPochhammer q (q ^ 2) (K + m + 1)
  have hs := (bound_fineRemS hq K).1.of_norm
  have h1 : fineRemS q K = q ^ (2 * K * (K + 1) + 1) / qPochhammer q (q ^ 2) (K + 1) +
      ∑' m : ℕ, f (m + 1) := by
    change (∑' m : ℕ, f m) = _; rw [hs.tsum_eq_zero_add]; dsimp [f]
    rw [show (2 * K + 1) * K + K + 1 = 2 * K * (K + 1) + 1 by ring]
  have ht : (∑' m : ℕ, f (m + 1)) - (∑' m : ℕ, q ^ (2 * K + 1) * f m) = fineRemS q (K + 1) := by
    rw [← ((summable_nat_add_iff 1).mpr hs).tsum_sub (hs.mul_left (q ^ (2 * K + 1))), fineRemS]
    refine tsum_congr fun m ↦ ?_
    have hp a (ha : a = K + m + 1) : qPochhammer q (q ^ 2) (a + 1) =
        qPochhammer q (q ^ 2) (K + m + 1) * (1 - q ^ (2 * (K + m + 1) + 1)) := by
      subst ha; rw [qPochhammer_succ, show q * (q ^ 2) ^ (K + m + 1) = q ^ (2 * (K + m + 1) + 1)
        by ring]
    rw [show K + (m + 1) + 1 = (K + m + 1) + 1 by omega, hp (K + m + 1) rfl,
      show K + 1 + m + 1 = (K + 1 + m) + 1 by omega, hp (K + 1 + m) (by omega)]
    field_simp [qP_odd_ne0 hq (K + m + 1),
      one_sub_qpow_ne0 hq (by omega : 1 ≤ 2 * (K + m + 1) + 1)]
    rw [show q ^ ((2 * K + 1) * (K + (m + 1)) + K + 1) - (1 - q ^ (2 * (K + m + 1) + 1)) *
        q ^ (2 * K + 1) * q ^ ((2 * K + 1) * (K + m) + K + 1) =
        q ^ ((2 * K + 1) * (K + m) + K + 1) * q ^ (2 * K + 1) * q ^ (2 * (K + m + 1) + 1) by
        rw [show (2 * K + 1) * (K + (m + 1)) + K + 1 =
          ((2 * K + 1) * (K + m) + K + 1) + (2 * K + 1) by ring, pow_add]; ring,
      ← pow_add, ← pow_add]; congr 1; ring
  have h2 : q ^ (2 * K + 1) * fineRemS q K = ∑' m : ℕ, q ^ (2 * K + 1) * f m := tsum_mul_left.symm
  linear_combination h1 - h2 + ht

/-- Fine's third-order mock theta identity $q \omega(q) = A_\omega(q)$ for `‖q‖ < 1`. -/
theorem mul_mockThetaOmega_eq_aOmegaSeries {q : ℂ} (hq : ‖q‖ < 1) :
    q * mockThetaOmega q = aOmegaSeries q := by
  have hq2 := nsq_lt1 hq; set c := qPochhammerInf ‖q‖ ‖q ^ 2‖
  obtain ⟨hc, _⟩ := norm_qP_ge_inf (norm_nonneg q) hq hq2 le_rfl 0
  let R : ℕ → ℂ := fun K ↦ fineRemS q K / qPochhammer q (q ^ 2) K
  have htele (K : ℕ) : R K - R (K + 1) =
      q ^ (2 * K * (K + 1) + 1) / (qPochhammer q (q ^ 2) (K + 1)) ^ 2 := by
    have hp : qPochhammer q (q ^ 2) (K + 1) =
        qPochhammer q (q ^ 2) K * (1 - q ^ (2 * K + 1)) := by
      rw [qPochhammer_succ, show q * (q ^ 2) ^ K = q ^ (2 * K + 1) by ring]
    dsimp [R]; rw [hp]
    field_simp [qP_odd_ne0 hq K, one_sub_qpow_ne0 hq (by omega : 1 ≤ 2 * K + 1)]
    calc qPochhammer q (q ^ 2) K * (1 - q ^ (2 * K + 1)) *
          (fineRemS q K * (1 - q ^ (2 * K + 1)) - fineRemS q (K + 1))
        = qPochhammer q (q ^ 2) K * (1 - q ^ (2 * K + 1)) *
            ((1 - q ^ (2 * K + 1)) * fineRemS q K - fineRemS q (K + 1)) := by ring
      _ = q ^ (2 * K * (K + 1) + 1) := by
          rw [fineRemS_step hq K, hp, mul_div_cancel₀ _ (hp ▸ qP_odd_ne0 hq (K + 1))]
  have hqr : ‖(‖q‖ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
  have hR_lim : Tendsto R atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun K : ℕ ↦ (1 / (c ^ 2 * (1 - ‖q‖))) * ‖q‖ ^ K) (fun K ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqr).const_mul _)
    have h1mq : 0 < 1 - ‖q‖ := sub_pos.mpr hq; rw [norm_div]
    refine ((div_le_div_of_nonneg_right (bound_fineRemS hq K).2 (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) hc
        (norm_qP_ge_inf (norm_nonneg q) hq hq2 le_rfl K).2)).trans ?_
    rw [div_div, div_div, show c * ((1 - ‖q‖) * c) = c ^ 2 * (1 - ‖q‖) by ring,
      one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)) (by positivity)
  have hhasSum : HasSum
      (fun K : ℕ ↦ q ^ (2 * K * (K + 1) + 1) / (qPochhammer q (q ^ 2) (K + 1)) ^ 2) (R 0) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · simp_rw [show ∀ N : ℕ, (∑ K ∈ range N, q ^ (2 * K * (K + 1) + 1) /
          (qPochhammer q (q ^ 2) (K + 1)) ^ 2) = R 0 - R N from fun N ↦ by
        rw [sum_congr rfl fun K _ ↦ (htele K).symm, sum_range_sub']]
      simpa using tendsto_const_nhds.sub hR_lim
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun K ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (1 / c ^ 2))
      rw [norm_div, one_div_mul_eq_div]
      refine (div_le_div_of_nonneg_right
          (by rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith))
          (norm_nonneg _)).trans
          (div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg q) K) (pow_pos hc 2) (by
            have := (norm_qP_ge_inf (norm_nonneg q) hq hq2 le_rfl (K + 1)).2
            rw [norm_pow]; nlinarith))
  have hR0 : R 0 = aOmegaSeries q := by
    dsimp [R, fineRemS]; rw [qPochhammer_zero, div_one, aOmegaSeries_def]
    exact tsum_congr fun m ↦ by
      rw [show (2 * 0 + 1) * (0 + m) + 0 + 1 = m + 1 by omega, show 0 + m + 1 = m + 1 by omega]
  rw [mockThetaOmega_def, ← tsum_mul_left, ← hR0, ← hhasSum.tsum_eq]
  exact tsum_congr fun K ↦ by
    rw [← mul_div_assoc, show q * q ^ (2 * K * (K + 1)) = q ^ (2 * K * (K + 1) + 1) by ring]

/-! ### Combinatorial Conjugation and Bivariate Power-Series Identifications -/

/-- Conjugation of odd Ferrers diagrams identifies column counts $\widetilde{a}_{\omega,2}(m, n)$
with row counts $a_{\omega,2}(m, n)$. -/
theorem aOmegaTwoColBivar_eq_aOmegaTwoBivar (m n : ℕ) :
    aOmegaTwoColBivar m n = aOmegaTwoBivar m n := by
  rw [aOmegaTwoColBivar_def, aOmegaTwoBivar_def]
  refine Finset.card_bij (fun F _ ↦ F.conjugate)
    (fun F hF ↦ let ⟨hm, hc⟩ := Finset.mem_filter.mp hF
      Finset.mem_filter.mpr ⟨mem_aOmegaTwoSet_conjugate.mpr hm,
        (F.numRows_conjugate (mem_aOmegaTwoSet.mp hm)).trans hc⟩)
    (fun F₁ _ F₂ _ h ↦ by rw [← F₁.conjugate_conjugate, ← F₂.conjugate_conjugate, h])
    (fun G hG ↦ let ⟨hm, hr⟩ := Finset.mem_filter.mp hG
      ⟨G.conjugate, Finset.mem_filter.mpr ⟨mem_aOmegaTwoSet_conjugate.mpr hm,
        (G.numCols_conjugate (mem_aOmegaTwoSet.mp hm)).trans hr⟩, G.conjugate_conjugate⟩)

/-- Internal helper `card_parts_le_n` for Section 3 $\omega$-series identities. -/
theorem card_parts_le_n {n : ℕ} (p : n.Partition) : p.parts.card ≤ n := by
  have h (m : Multiset ℕ) (hm : ∀ a ∈ m, 0 < a) : m.card ≤ m.sum := by
    induction m using Multiset.induction_on with | empty => simp | cons a s ih =>
      have := hm a (Multiset.mem_cons_self a s)
      have := ih fun b hb ↦ hm b (Multiset.mem_cons_of_mem hb); simp; omega
  simpa [p.parts_sum] using h p.parts (fun _ ha ↦ p.parts_pos ha)
private lemma prod_map_const_one {α : Type*} [CommMonoid α] (m : Multiset ℕ) {c : α}
    (hc : c = 1) : (m.map fun _ ↦ c).prod = 1 :=
  Multiset.prod_eq_one fun _ hx ↦ by obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hx; exact hc
/-- Internal helper `sum_fib_filt` for Section 3 $\omega$-series identities. -/
theorem sum_fib_filt {α β : Type*} [AddCommMonoid β] (S : Finset α) (N : ℕ) (key : α → ℕ)
    (hmaps : ∀ x ∈ S, key x ∈ range N) (g : ℕ → α → β) :
    (∑ k ∈ range N, ∑ x ∈ S.filter (fun x ↦ key x = k), g k x) = ∑ x ∈ S, g (key x) x := by
  rw [← sum_fiberwise_of_maps_to hmaps]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ hx ↦ by rw [(Finset.mem_filter.mp hx).2]
/-- Internal helper `sum_fib_bivar` for Section 3 $\omega$-series identities. -/
theorem sum_fib_bivar {α β : Type*} [CommSemiring β] (S : Finset α) (N : ℕ) (key : α → ℕ)
    (hmaps : ∀ x ∈ S, key x < N) (u : β) :
    (∑ x ∈ S, u ^ key x) = ∑ m ∈ range N, ((S.filter fun x ↦ key x = m).card : β) * u ^ m := by
  simpa [sum_const, nsmul_eq_mul] using
    (sum_fib_filt S N key (fun x hx ↦ mem_range.mpr (hmaps x hx)) fun m _ ↦ u ^ m).symm
/-- Internal helper `oddPartsUpTo` for Section 3 $\omega$-series identities. -/
def oddPartsUpTo (k : ℕ) : Finset ℕ := (range (k + 1)).image (2 * · + 1)
/-- Internal helper `oddPartsUpTo_pos` for Section 3 $\omega$-series identities. -/
theorem oddPartsUpTo_pos (k a : ℕ) (ha : a ∈ oddPartsUpTo k) : 0 < a := by
  obtain ⟨j, _, rfl⟩ := mem_image.mp ha; omega
/-- Internal helper `prod_odd_inv_eq_qP_inv` for Section 3 $\omega$-series identities. -/
theorem prod_odd_inv_eq_qP_inv {α : Type*} [Field α] (Q : α) (k : ℕ) :
    (∏ a ∈ oddPartsUpTo k, (1 - Q ^ a)⁻¹) = (qPochhammer Q (Q ^ 2) (k + 1))⁻¹ := by
  rw [oddPartsUpTo, prod_image fun _ _ _ _ h ↦ by omega, prod_inv_distrib, qPochhammer_def]
  congr 1; exact prod_congr rfl fun _ _ ↦ by ring
/-- Internal helper `summable_oddPartsUpTo_const_wt` for Section 3 $\omega$-series identities. -/
theorem summable_oddPartsUpTo_const_wt {q : ℂ} (hq : ‖q‖ < 1) {B : ℕ → ℝ} (hB : Summable B)
    (f : ℕ → ℂ) (hf : ∀ k : ℕ, ‖f k‖ * ‖q‖ ^ (k + 1) ≤ B k * qPochhammerInf ‖q‖ (‖q‖ ^ 2)) :
    Summable fun k : ℕ ↦
      ‖f k‖ * ‖q‖ ^ (k + 1) * ∏ a ∈ oddPartsUpTo k, (1 - ‖(1 : ℂ)‖ * ‖q‖ ^ a)⁻¹ := by
  have hq2 : ‖q‖ ^ 2 < 1 := by nlinarith [norm_nonneg q]
  have hc := qPInf_pos (norm_nonneg q) hq (by positivity) hq2
  have hs k : (∏ a ∈ oddPartsUpTo k, (1 - ‖(1 : ℂ)‖ * ‖q‖ ^ a)⁻¹) =
      (qPochhammer ‖q‖ (‖q‖ ^ 2) (k + 1))⁻¹ := by
    simpa only [norm_one, one_mul] using prod_odd_inv_eq_qP_inv ‖q‖ k
  refine Summable.of_nonneg_of_le (fun k ↦ by
      rw [hs k]; exact mul_nonneg (by positivity)
        (inv_nonneg.mpr (qPochhammer_pos hq (by positivity) hq2.le (k + 1)).le))
    (fun k ↦ by
      rw [hs k, ← div_eq_mul_inv]
      exact (div_le_div_of_nonneg_left (by positivity) hc
        (qP_real_ge_inf (norm_nonneg q) hq (by positivity) hq2 le_rfl (k + 1))).trans
        ((div_le_iff₀ hc).mpr (hf k))) hB
/-- Internal helper `restrictedParts` for Section 3 $\omega$-series identities. -/
def restrictedParts (S : Finset ℕ) (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ ∀ a ∈ p.parts, a ∈ S
/-- Internal helper `norm_multiset_map_prod` for Section 3 $\omega$-series identities. -/
theorem norm_multiset_map_prod (m : Multiset ℕ) (f : ℕ → ℂ) :
    ‖(m.map f).prod‖ = (m.map (‖f ·‖)).prod := by
  induction m using Multiset.induction_on with | empty => simp | cons _ _ ih => simp [ih]
private lemma ofReal_multiset_map_prod (m : Multiset ℕ) (f : ℕ → ℝ) :
    ((m.map f).prod : ℂ) = (m.map (fun a ↦ (f a : ℂ))).prod := by
  induction m using Multiset.induction_on with | empty => simp | cons _ _ ih => simp [ih]
/-- Internal helper `tsum_ite_ge_shift` for Section 3 $\omega$-series identities. -/
theorem tsum_ite_ge_shift {α : Type*} [AddCommMonoid α] [TopologicalSpace α] (M : ℕ)
    (f : ℕ → α) : (∑' n : ℕ, if M ≤ n then f n else 0) = ∑' m : ℕ, f (m + M) := by
  have hsup : Function.support (fun n ↦ if M ≤ n then f n else 0) ⊆ Set.range (· + M) :=
    fun n hn ↦ ⟨n - M, Nat.sub_add_cancel <| by_contra fun h ↦
      Function.mem_support.mp hn (ite_eq_right_iff.mpr fun h' ↦ absurd h' h)⟩
  rw [← (add_left_injective M).tsum_eq hsup]
  exact tsum_congr fun m ↦ ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
/-- Internal helper `double_tsum_comm` for Section 3 $\omega$-series identities. -/
theorem double_tsum_comm {P : ℕ → ℕ → ℂ} {R : ℕ → ℕ → ℝ} (hR0 : ∀ k n, 0 ≤ R k n)
    (hPR : ∀ k n, ‖P k n‖ ≤ R k n) (hR_row : ∀ k, Summable (R k))
    (hR_col : Summable fun k ↦ ∑' n, R k n) :
    (Summable fun n : ℕ ↦ ∑' k : ℕ, R k n) ∧
      ((∑' k : ℕ, ∑' n : ℕ, P k n) = ∑' n : ℕ, ∑' k : ℕ, P k n) := by
  have hRp := (summable_prod_of_nonneg (f := fun x : ℕ × ℕ ↦ R x.1 x.2)
    fun x ↦ hR0 x.1 x.2).mpr ⟨hR_row, hR_col⟩
  have hPp : Summable (fun x : ℕ × ℕ ↦ P x.1 x.2) :=
    Summable.of_norm <| hRp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ hPR x.1 x.2)
  exact ⟨((summable_prod_of_nonneg fun x : ℕ × ℕ ↦ hR0 x.2 x.1).mp hRp.prod_symm).2,
    hPp.tsum_comm.symm⟩
private lemma multiset_bind_replicate_parts {S : Finset ℕ} {p : Multiset ℕ}
    (hp : ∀ a ∈ p, a ∈ S) : (S.val.bind fun a ↦ Multiset.replicate (p.count a) a) = p := by
  refine Multiset.ext.mpr fun b ↦ ?_
  rw [Multiset.count_bind, Multiset.map_congr rfl fun a _ ↦
    Multiset.count_replicate b a (p.count a), ← sum_eq_multiset_sum]
  by_cases hb : b ∈ S
  · rw [sum_eq_single b (fun x _ h ↦ by split_ifs with h' <;> [exact absurd h' h; rfl])
      (fun h ↦ absurd hb h)]; simp
  · rw [Finset.sum_eq_zero fun x hx ↦ by rw [ite_eq_right_iff]; rintro rfl; exact absurd hx hb,
      Multiset.count_eq_zero.mpr fun hm ↦ hb (hp b hm)]
private def restrictedPartsEquiv (S : Finset ℕ) (hS : ∀ a ∈ S, 0 < a) :
    (S → ℕ) ≃ Σ n : ℕ, restrictedParts S n where
  toFun f := ⟨∑ a : S, a.1 * f a,
    ⟨⟨S.attach.val.bind fun a ↦ Multiset.replicate (f a) a.1,
      fun hb ↦ (Multiset.mem_replicate.mp (Multiset.mem_bind.mp hb).choose_spec.2).2 ▸
        hS _ (Multiset.mem_bind.mp hb).choose.2,
      by rw [Multiset.sum_bind, Multiset.map_congr rfl fun a _ ↦ by
           rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]]
         exact (sum_coe_sort_eq_attach S (fun a ↦ a.1 * f a)).symm⟩,
     Finset.mem_filter.mpr ⟨mem_univ _, fun b hb ↦
       (Multiset.mem_replicate.mp (Multiset.mem_bind.mp hb).choose_spec.2).2 ▸
         (Multiset.mem_bind.mp hb).choose.2⟩⟩⟩
  invFun r a := r.2.1.parts.count a.1
  left_inv f := funext fun a ↦ by
    change (S.attach.val.bind fun x ↦ Multiset.replicate (f x) x.1).count a.1 = f a
    rw [Multiset.count_bind, Multiset.map_congr rfl fun x _ ↦ Multiset.count_replicate _ _ _,
      ← sum_eq_multiset_sum]
    rw [sum_eq_single a (fun x _ h ↦ ite_eq_right_iff.mpr fun e ↦ absurd (Subtype.ext e) h)
      (fun h ↦ absurd (mem_attach _ _) h)]; simp
  right_inv r := by
    obtain ⟨n, ⟨p, hp'⟩⟩ := r
    have hp := multiset_bind_replicate_parts fun a ha ↦ (Finset.mem_filter.mp hp').2 a ha
    have hs : (∑ a : S, a.1 * p.parts.count a.1) = n := by
      have h := congrArg Multiset.sum hp
      rw [Multiset.sum_bind, Multiset.map_congr rfl fun a _ ↦ by
        rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]] at h
      change ∑ a ∈ S, a * p.parts.count a = p.parts.sum at h
      rw [sum_coe_sort S fun a ↦ a * p.parts.count a, h, p.parts_sum]
    have hmap (m : Multiset { x // x ∈ S.val }) :
        (m.bind fun a ↦ Multiset.replicate (p.parts.count a.1) a.1) =
          (m.map Subtype.val).bind fun a ↦ Multiset.replicate (p.parts.count a) a :=
      Multiset.induction_on m (by simp) fun x s ih ↦ by
        rw [Multiset.cons_bind, Multiset.map_cons, Multiset.cons_bind, ih]
    refine Sigma.ext hs ?_
    have hheq : ∀ (m : ℕ) (_ : m = n) (x : restrictedParts S m),
        x.1.parts = p.parts → HEq x (⟨p, hp'⟩ : restrictedParts S n) := by
      rintro _ rfl ⟨x, hx⟩ hx'; exact heq_of_eq (Subtype.ext (Nat.Partition.ext hx'))
    refine hheq _ hs _ ?_
    change (S.attach.val.bind fun a ↦ Multiset.replicate (p.parts.count a.1) a.1) = p.parts
    rw [S.attach_val]; exact (hmap S.val.attach).trans (by rw [Multiset.attach_map_val]; exact hp)
private lemma tsum_finset_pi_prod {S : Finset ℕ} (F : ℕ → ℕ → ℂ)
    (hF : ∀ a ∈ S, Summable fun c : ℕ ↦ ‖F a c‖) :
    (Summable fun f : S → ℕ ↦ ‖∏ a : S, F a.1 (f a)‖) ∧
      (∑' f : S → ℕ, ∏ a : S, F a.1 (f a)) = ∏ a ∈ S, ∑' c : ℕ, F a c := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨(hasSum_fintype _).summable, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨ihs, ihe⟩ := ih fun b hb ↦ hF b (mem_insert_of_mem hb)
    let e : (↥(insert a S) → ℕ) ≃ ℕ × (S → ℕ) :=
      { toFun := fun f ↦ (f ⟨a, mem_insert_self a S⟩, fun i ↦ f ⟨i.1, mem_insert_of_mem i.2⟩)
        invFun := fun p i ↦ if h : i.1 = a then p.1 else p.2 ⟨i.1,
          (mem_insert.mp i.2).resolve_left h⟩
        left_inv := fun f ↦ funext fun i ↦ by
          dsimp; split_ifs with h <;> [exact congrArg f (Subtype.ext h.symm); rfl]
        right_inv := fun p ↦ Prod.ext (by simp) (funext fun i ↦ by
          dsimp; split_ifs with h <;> [exact absurd (h ▸ i.2) ha; rfl]) }
    have hm (p : ℕ × (S → ℕ)) :
        (∏ i : ↥(insert a S), F i.1 (e.symm p i)) = F a p.1 * ∏ i : S, F i.1 (p.2 i) := by
      have ha0 : (⟨a, mem_insert_self a S⟩ : ↥(insert a S)) ∈ (univ : Finset ↥(insert a S)) :=
        mem_univ _
      rw [← mul_prod_erase univ (fun i : ↥(insert a S) ↦ F i.1 (e.symm p i)) ha0]
      congr 1; · dsimp [e]; simp
      · refine (prod_bij (fun (j : ↥(insert a S)) hj ↦ ⟨j.1, (mem_insert.mp j.2).resolve_left
            fun h ↦ (mem_erase.mp hj).1 (Subtype.ext h)⟩)
          (fun _ _ ↦ mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S → ℕ) h))
          (fun i _ ↦ ⟨⟨i.1, mem_insert_of_mem i.2⟩,
            mem_erase.mpr ⟨fun h ↦ ha (by
              have h' : i.1 = a := congrArg (Subtype.val : ↥(insert a S) → ℕ) h
              exact h' ▸ i.2), mem_univ _⟩, rfl⟩)
          fun j hj ↦ ?_)
        have hj_ne : j.1 ≠ a := fun h ↦ (mem_erase.mp hj).1 (Subtype.ext h)
        dsimp [e]; split_ifs with h <;> [exact absurd h hj_ne; rfl]
    have hha := hF a (mem_insert_self a S)
    have hne : Summable fun p : ℕ × (S → ℕ) ↦ ‖∏ i : ↥(insert a S), F i.1 (e.symm p i)‖ :=
      (hha.mul_of_nonneg ihs (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
        fun p ↦ by rw [← norm_mul, ← hm p]
    exact ⟨(Equiv.summable_iff e.symm).mp hne, by
      rw [← e.symm.tsum_eq (fun f ↦ ∏ i : ↥(insert a S), F i.1 (f i)), tsum_congr hm,
        ← tsum_mul_tsum_of_summable_norm hha ihs, ihe, prod_insert ha]⟩
/-- Internal helper `tsum_restrictedParts` for Section 3 $\omega$-series identities. -/
theorem tsum_restrictedParts (S : Finset ℕ) (hS : ∀ a ∈ S, 0 < a) (wt : ℕ → ℂ) {q : ℂ}
    (hwt : ∀ a ∈ S, ‖wt a * q ^ a‖ < 1) (k₀ : ℕ) (A : ℂ) :
    (Summable fun n : ℕ ↦ (if k₀ ≤ n then
        ‖A‖ * (∑ r ∈ restrictedParts S (n - k₀), (r.parts.map (‖wt ·‖)).prod) else 0) * ‖q‖ ^ n) ∧
      (∑' n : ℕ, (if k₀ ≤ n then
          A * (∑ r ∈ restrictedParts S (n - k₀), (r.parts.map wt).prod) else 0) * q ^ n) =
        A * q ^ k₀ * ∏ a ∈ S, (1 - wt a * q ^ a)⁻¹ := by
  have h1 := tsum_finset_pi_prod (S := S) (fun a c ↦ (wt a * q ^ a) ^ c) fun a ha ↦ by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (hwt a ha)
  have hw (f : S → ℕ) : (∏ a : S, (wt a.1 * q ^ a.1) ^ f a) =
      ((restrictedPartsEquiv S hS f).2.1.parts.map wt).prod *
        q ^ (restrictedPartsEquiv S hS f).1 := by
    have hp : ((restrictedPartsEquiv S hS f).2.1.parts.map wt).prod = ∏ a : S, wt a.1 ^ f a := by
      change ((S.attach.val.bind fun a ↦ Multiset.replicate (f a) a.1).map wt).prod = _
      rw [Multiset.map_bind, Multiset.prod_bind]
      rw [← prod_eq_multiset_prod, ← univ_eq_attach]; exact prod_congr rfl fun a _ ↦ by simp
    rw [hp, prod_congr rfl fun a _ ↦ mul_pow _ _ _, prod_mul_distrib,
      prod_congr rfl fun a _ ↦ (pow_mul q a.1 (f a)).symm, prod_pow_eq_pow_sum]; rfl
  have hs_n : Summable fun m : ℕ ↦
      (∑ r ∈ restrictedParts S m, (r.parts.map (‖wt ·‖)).prod) * ‖q‖ ^ m :=
    (((summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mp
      ((restrictedPartsEquiv S hS).symm.summable_iff.mpr h1.1)).2).congr fun m ↦ by
        rw [tsum_fintype, ← sum_coe_sort (restrictedParts S m), sum_mul]
        exact sum_congr rfl fun r _ ↦ by
          have h := congrArg norm (hw ((restrictedPartsEquiv S hS).symm ⟨m, r⟩))
          rwa [(restrictedPartsEquiv S hS).apply_symm_apply ⟨m, r⟩, norm_mul, norm_pow,
            norm_multiset_map_prod] at h
  have he_n : (∑' m : ℕ, (∑ r ∈ restrictedParts S m, (r.parts.map wt).prod) * q ^ m) =
      ∏ a ∈ S, (1 - wt a * q ^ a)⁻¹ := by
    rw [← prod_congr rfl fun a ha ↦ tsum_geometric_of_norm_lt_one (hwt a ha), ← h1.2,
      ← (restrictedPartsEquiv S hS).symm.tsum_eq,
      (((restrictedPartsEquiv S hS).symm.summable_iff.mpr h1.1).of_norm).tsum_sigma'
        fun _ ↦ (hasSum_fintype _).summable]
    refine tsum_congr fun m ↦ ?_; rw [tsum_fintype, ← sum_coe_sort (restrictedParts S m), sum_mul]
    exact sum_congr rfl fun r _ ↦ by
      have h := (hw ((restrictedPartsEquiv S hS).symm ⟨m, r⟩)).symm
      rwa [(restrictedPartsEquiv S hS).apply_symm_apply ⟨m, r⟩] at h
  refine ⟨(summable_nat_add_iff k₀).mp ((hs_n.mul_left (‖A‖ * ‖q‖ ^ k₀)).congr fun m ↦ by
    rw [ite_eq_left_iff.mpr (by omega), Nat.add_sub_cancel, pow_add]; ring), ?_⟩
  rw [show (fun n ↦ (if k₀ ≤ n then
      A * (∑ r ∈ restrictedParts S (n - k₀), (r.parts.map wt).prod) else 0) * q ^ n) =
      fun n ↦ if k₀ ≤ n then A * (∑ r ∈ restrictedParts S (n - k₀),
        (r.parts.map wt).prod) * q ^ n else 0 from funext fun n ↦ by split_ifs <;> simp,
    tsum_ite_ge_shift k₀,
    tsum_congr fun m ↦ show (A * ∑ r ∈ restrictedParts S (m + k₀ - k₀),
        (r.parts.map wt).prod) * q ^ (m + k₀) =
      (A * q ^ k₀) * ((∑ r ∈ restrictedParts S m, (r.parts.map wt).prod) * q ^ m) by
      rw [Nat.add_sub_cancel, pow_add]; ring,
    tsum_mul_left, he_n]
/-- Internal helper `real_tsum_restrictedParts` for Section 3 $\omega$-series identities. -/
theorem real_tsum_restrictedParts (S : Finset ℕ) (hS : ∀ a ∈ S, 0 < a) (wt : ℕ → ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hwt : ∀ a ∈ S, ‖wt a‖ * r ^ a < 1) (hnn : ∀ a ∈ S, 0 ≤ wt a)
    (k₀ : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    (Summable fun n : ℕ ↦ (if k₀ ≤ n then
        A * (∑ p ∈ restrictedParts S (n - k₀), (p.parts.map wt).prod) else 0) * r ^ n) ∧
      (∑' n : ℕ, (if k₀ ≤ n then
          A * (∑ p ∈ restrictedParts S (n - k₀), (p.parts.map wt).prod) else 0) * r ^ n) =
        A * r ^ k₀ * ∏ a ∈ S, (1 - wt a * r ^ a)⁻¹ := by
  have h1 := tsum_restrictedParts S hS (fun a ↦ (wt a : ℂ)) (q := (r : ℂ)) (fun a ha ↦ by
    rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact hwt a ha) k₀ (A : ℂ)
  have hcast n : (((if k₀ ≤ n then
      A * (∑ p ∈ restrictedParts S (n - k₀), (p.parts.map wt).prod) else 0) * r ^ n : ℝ) : ℂ) =
      (if k₀ ≤ n then (A : ℂ) * ∑ p ∈ restrictedParts S (n - k₀),
        (p.parts.map fun a ↦ (wt a : ℂ)).prod else 0) * (r : ℂ) ^ n := by
    split_ifs <;> [push_cast; simp]; congr 2
    exact sum_congr rfl fun p _ ↦ ofReal_multiset_map_prod p.parts wt
  refine ⟨h1.1.congr fun n ↦ by
    rw [Complex.norm_of_nonneg hA, Complex.norm_of_nonneg hr0]; split_ifs with hk
    · congr 2; exact sum_congr rfl fun p hp ↦ congrArg Multiset.prod (Multiset.map_congr rfl
        fun a ha ↦ by rw [Complex.norm_real,
          Real.norm_of_nonneg (hnn a ((Finset.mem_filter.mp hp).2 a ha))])
    · rfl, Complex.ofReal_injective <| by
    rw [Complex.ofReal_tsum, tsum_congr hcast, h1.2]; push_cast; rfl⟩
/-- Internal helper `omega_eq_tsum_eq` for Section 3 $\omega$-series identities. -/
theorem omega_eq_tsum_eq {c₁ c₂ : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hs₁ : Summable fun n : ℕ ↦ ‖c₁ n‖ * r ^ n) (hs₂ : Summable fun n : ℕ ↦ ‖c₂ n‖ * r ^ n)
    (heq : ∀ q : ℂ, ‖q‖ < r → (∑' n : ℕ, c₁ n * q ^ n) = ∑' n : ℕ, c₂ n * q ^ n) : c₁ = c₂ := by
  have hp {c : ℕ → ℂ} (hc : Summable fun n ↦ ‖c n‖ * r ^ n) :
      HasFPowerSeriesAt (fun z ↦ ∑' n, c n * z ^ n)
        (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff]; filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
    rw [mem_ball, dist_zero_right] at hz
    simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add, mul_comm (z ^ _)]
    exact (Summable.of_norm_bounded hc fun n ↦ by
      rw [norm_mul, norm_pow]; exact mulLeL (pow_le_pow_left₀ (norm_nonneg z) hz.le n)
        (norm_nonneg _)).hasSum
  exact (FormalMultilinearSeries.ofScalars_series_eq_iff ℂ c₁ c₂).mp <|
    (hp hs₁).eq_formalMultilinearSeries_of_eventually (hp hs₂) <| by
      filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
      rw [mem_ball, dist_zero_right] at hz; exact heq z hz
/-- Internal helper `oddFerrersRowEquiv` for Section 3 $\omega$-series identities. -/
def oddFerrersRowEquiv {k n : ℕ} (hkn : k + 1 ≤ n) :
    ((aOmegaTwoSet n).filter fun F ↦ F.firstRow = k + 1) ≃
      restrictedParts (oddPartsUpTo k) (n - (k + 1)) where
  toFun F := ⟨⟨F.1.rest.parts, F.1.rest.parts_pos, by
      have := F.1.firstRow_add_sum_rest; have := (Finset.mem_filter.mp F.2).2; omega⟩,
    Finset.mem_filter.mpr ⟨mem_univ _, fun a ha ↦ by
      obtain ⟨j, rfl⟩ := F.1.rest_odd a ha; have := F.1.rest_bound (2 * j + 1) ha
      have := (Finset.mem_filter.mp F.2).2
      exact mem_image.mpr ⟨j, mem_range.mpr (by omega), rfl⟩⟩⟩
  invFun r := ⟨⟨k + 1, r.1, hkn,
      fun a ha ↦ ⟨(mem_image.mp ((Finset.mem_filter.mp r.2).2 a ha)).choose,
        (mem_image.mp ((Finset.mem_filter.mp r.2).2 a ha)).choose_spec.2.symm⟩,
      fun a ha ↦ by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp ((Finset.mem_filter.mp r.2).2 a ha)
        have := mem_range.mp hj; omega⟩,
    Finset.mem_filter.mpr ⟨mem_aOmegaTwoSet.mpr (by dsimp; omega), rfl⟩⟩
  left_inv F := Subtype.ext (OddFerrersDiagram.ext (Finset.mem_filter.mp F.2).2.symm rfl)
  right_inv _ := Subtype.ext (Nat.Partition.ext rfl)
private lemma firstRow_filter_eq (n k : ℕ) :
    (aOmegaTwoSet n).filter (fun F ↦ F.firstRow - 1 = k) =
      (aOmegaTwoSet n).filter (fun F ↦ F.firstRow = k + 1) := by
  ext F; simp only [Finset.mem_filter]
  exact and_congr_right fun h1 ↦ by have := mem_aOmegaTwoSet.mp h1; omega
/-- Internal helper `tsum_oddFerrers_wt` for Section 3 $\omega$-series identities. -/
theorem tsum_oddFerrers_wt (top wt : ℕ → ℂ) {q : ℂ}
    (hwt : ∀ k : ℕ, ∀ a ∈ oddPartsUpTo k, ‖wt a * q ^ a‖ < 1)
    (hcol : Summable fun k : ℕ ↦ ‖top k‖ * ‖q‖ ^ (k + 1) *
      ∏ a ∈ oddPartsUpTo k, (1 - ‖wt a‖ * ‖q‖ ^ a)⁻¹) :
    (Summable fun n : ℕ ↦
        (∑ F ∈ aOmegaTwoSet n, ‖top (F.firstRow - 1)‖ * (F.rest.parts.map (‖wt ·‖)).prod) *
          ‖q‖ ^ n) ∧
      (∑' k : ℕ, top k * q ^ (k + 1) * ∏ a ∈ oddPartsUpTo k, (1 - wt a * q ^ a)⁻¹) =
        ∑' n : ℕ, (∑ F ∈ aOmegaTwoSet n, top (F.firstRow - 1) * (F.rest.parts.map wt).prod) *
          q ^ n := by
  have hbij {α : Type} [CommSemiring α] (t w : ℕ → α) (k n : ℕ) :
      (∑ F ∈ (aOmegaTwoSet n).filter (fun F ↦ F.firstRow = k + 1),
        t k * (F.rest.parts.map w).prod) = if k + 1 ≤ n then
          t k * ∑ r ∈ restrictedParts (oddPartsUpTo k) (n - (k + 1)), (r.parts.map w).prod
        else 0 := by
    by_cases hkn : k + 1 ≤ n
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkn h), mul_sum]
      exact sum_bij (fun F hF ↦ (oddFerrersRowEquiv hkn ⟨F, hF⟩).1)
        (fun F hF ↦ (oddFerrersRowEquiv hkn ⟨F, hF⟩).2)
        (fun _ _ _ _ h ↦ congrArg Subtype.val
          ((oddFerrersRowEquiv hkn).injective (Subtype.ext h)))
        (fun r hr ↦ ⟨((oddFerrersRowEquiv hkn).symm ⟨r, hr⟩).1,
          ((oddFerrersRowEquiv hkn).symm ⟨r, hr⟩).2,
          congrArg Subtype.val ((oddFerrersRowEquiv hkn).apply_symm_apply ⟨r, hr⟩)⟩)
        (fun _ _ ↦ rfl)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn]
      exact sum_eq_zero fun F hF ↦
        absurd (by have := (Finset.mem_filter.mp hF).2; have := F.firstRow_le; omega) hkn
  let P : ℕ → ℕ → ℂ := fun k n ↦ (if k + 1 ≤ n then
    top k * ∑ r ∈ restrictedParts (oddPartsUpTo k) (n - (k + 1)), (r.parts.map wt).prod else 0) *
      q ^ n
  let R : ℕ → ℕ → ℝ := fun k n ↦ (if k + 1 ≤ n then ‖top k‖ *
    ∑ r ∈ restrictedParts (oddPartsUpTo k) (n - (k + 1)), (r.parts.map (‖wt ·‖)).prod else 0) *
      ‖q‖ ^ n
  have hRr k := tsum_restrictedParts (oddPartsUpTo k) (oddPartsUpTo_pos k) wt (hwt k) (k +
      1) (top k)
  have hR_real k := real_tsum_restrictedParts (oddPartsUpTo k) (oddPartsUpTo_pos k)
    (fun a ↦ ‖wt a‖) (norm_nonneg q)
    (fun a ha ↦ by simpa [Real.norm_of_nonneg, norm_mul, norm_pow] using hwt k a ha)
    (fun _ _ ↦ norm_nonneg _) (k + 1) (norm_nonneg (top k))
  obtain ⟨hRn, hcomm⟩ := double_tsum_comm (P := P) (R := R)
    (fun k n ↦ by
      dsimp only [R]; split_ifs <;> [exact mul_nonneg (mul_nonneg (norm_nonneg _) (sum_nonneg
        fun _ _ ↦ Multiset.prod_nonneg fun x hx ↦ by
          obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg _)) (by positivity);
        exact mul_nonneg le_rfl (by positivity)])
    (fun k n ↦ by
      dsimp only [P, R]; rw [norm_mul, norm_pow]; refine mulLeR ?_ (by positivity)
      split_ifs <;> [rw [norm_mul]; simp]
      exact mulLeL ((norm_sum_le _ _).trans (sum_le_sum fun r _ ↦
        (norm_multiset_map_prod _ _).le)) (norm_nonneg _))
    (fun k ↦ (hR_real k).1) (hcol.congr fun k ↦ ((hR_real k).2).symm)
  have hfib {α : Type} [CommSemiring α] (t w : ℕ → α) (n : ℕ) :
      (∑ k ∈ range n, ∑ F ∈ (aOmegaTwoSet n).filter (fun F ↦ F.firstRow = k + 1),
        t k * (F.rest.parts.map w).prod) =
        ∑ F ∈ aOmegaTwoSet n, t (F.firstRow - 1) * (F.rest.parts.map w).prod := by
    simpa [firstRow_filter_eq] using sum_fib_filt (aOmegaTwoSet n) n (fun F ↦ F.firstRow - 1)
      (fun F hF ↦ mem_range.mpr (by have := mem_aOmegaTwoSet.mp hF; have := F.firstRow_le; omega))
      fun k F ↦ t k * (F.rest.parts.map w).prod
  refine ⟨hRn.congr fun n ↦ ?_, ?_⟩
  · rw [tsum_eq_sum (s := range n) fun k hk ↦ by
        rw [mem_range] at hk; dsimp only [R]; rw [ite_eq_right_iff.mpr (by omega), zero_mul],
      ← sum_mul]; congr 1
    exact (sum_congr rfl fun k _ ↦
      (hbij (α := ℝ) (fun i ↦ ‖top i‖) (fun x ↦ ‖wt x‖) k n).symm).trans (hfib _ _ n)
  · rw [tsum_congr fun k ↦ (hRr k).2.symm, hcomm]; refine tsum_congr fun n ↦ ?_
    rw [tsum_eq_sum (s := range n) fun k hk ↦ by
        rw [mem_range] at hk; dsimp only [P]; rw [ite_eq_right_iff.mpr (by omega), zero_mul],
      ← sum_mul]; congr 1
    exact (sum_congr rfl fun k _ ↦ (hbij (α := ℂ) top wt k n).symm).trans (hfib top wt n)
/-- Internal helper `aOmegaTwoTilde_sum_eq` for Section 3 $\omega$-series identities. -/
theorem aOmegaTwoTilde_sum_eq {z q : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    (Summable fun n : ℕ ↦
        (∑ m ∈ range (n + 1), (aOmegaTwoColBivar m n : ℝ) * ‖z‖ ^ m) * ‖q‖ ^ n) ∧
      aOmegaTwoTildeBivarSeries z q =
        ∑' n : ℕ, (∑ m ∈ range (n + 1), (aOmegaTwoColBivar m n : ℂ) * z ^ m) * q ^ n := by
  have hc_pos := qPInf_pos (norm_nonneg q) hq (pow_nonneg (norm_nonneg q) 2)
    (by nlinarith [norm_nonneg q])
  have hcol := summable_oddPartsUpTo_const_wt hq
    ((summable_geometric_of_lt_one (norm_nonneg _) hzq).mul_left
      (‖z * q‖ / qPochhammerInf ‖q‖ (‖q‖ ^ 2)))
    (fun k ↦ z ^ (k + 1)) fun k ↦ le_of_eq <| by
      rw [norm_pow, ← mul_pow, ← norm_mul, pow_succ']; field_simp [hc_pos.ne']
  obtain ⟨hs_n, hmain⟩ := tsum_oddFerrers_wt (fun k ↦ z ^ (k + 1)) (fun _ ↦ 1)
    (fun k a ha ↦ by
      rw [one_mul, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (oddPartsUpTo_pos k a ha).ne')
    hcol
  have hfib {α : Type} [CommSemiring α] (x : α) (n : ℕ) :
      (∑ F ∈ aOmegaTwoSet n, x ^ (F.firstRow - 1 + 1)) =
        ∑ m ∈ range (n + 1), (aOmegaTwoColBivar m n : α) * x ^ m := by
    rw [sum_congr rfl fun F hF ↦ by
        rw [Nat.sub_add_cancel (mem_aOmegaTwoSet.mp hF), ← F.numCols_def],
      sum_fib_bivar (aOmegaTwoSet n) (n + 1) (·.numCols)
        (fun F _ ↦ by rw [F.numCols_def]; exact Nat.lt_succ_of_le F.firstRow_le)]
    exact sum_congr rfl fun m _ ↦ by rw [aOmegaTwoColBivar_def]
  refine ⟨hs_n.congr fun n ↦ by
    congr 1; rw [← hfib (α := ℝ) ‖z‖ n]
    exact sum_congr rfl fun F _ ↦ by rw [norm_pow, prod_map_const_one _ norm_one, mul_one], ?_⟩
  have hrew : aOmegaTwoTildeBivarSeries z q = ∑' k : ℕ, z ^ (k + 1) * q ^ (k + 1) *
      ∏ a ∈ oddPartsUpTo k, (1 - 1 * q ^ a)⁻¹ := by
    rw [aOmegaTwoTildeBivarSeries_def]
    refine tsum_congr fun k ↦ ?_
    rw [div_eq_mul_inv, ← prod_odd_inv_eq_qP_inv q k]
    congr 1; exact prod_congr rfl fun _ _ ↦ by rw [one_mul]
  rw [hrew, hmain]
  refine tsum_congr fun n ↦ congrArg (· * q ^ n) ?_
  rw [← hfib (α := ℂ) z n]; exact sum_congr rfl fun F _ ↦ by rw [prod_map_const_one _ rfl,
    mul_one]

/-- Power-series expansion of $\widetilde{A}_{\omega,2}(z; q)$ in terms of column counts
$\widetilde{a}_{\omega,2}(m, n)$ for `‖q‖ < 1` and `‖z * q‖ < 1`. -/
theorem aOmegaTwoTildeBivarSeries_eq_tsum_bivar {z q : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    aOmegaTwoTildeBivarSeries z q =
      ∑' n : ℕ, (∑ m ∈ range (n + 1), (aOmegaTwoColBivar m n : ℂ) * z ^ m) * q ^ n :=
  (aOmegaTwoTilde_sum_eq hq hzq).2

/-- Power-series expansion of $A_{\omega,2}(z; q)$ in terms of row counts $a_{\omega,2}(m, n)$ for
`‖q‖ < 1` and `‖z * q‖ < 1`. -/
theorem aOmegaTwoBivarSeries_eq_tsum_bivar {z q : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    aOmegaTwoBivarSeries z q =
      ∑' n : ℕ, (∑ m ∈ range (n + 1), (aOmegaTwoBivar m n : ℂ) * z ^ m) * q ^ n := by
  rw [← aOmegaTwoTildeBivarSeries_eq_aOmegaTwoBivarSeries hq hzq,
    aOmegaTwoTildeBivarSeries_eq_tsum_bivar hq hzq]
  exact tsum_congr fun n ↦ congrArg (· * q ^ n) <|
    sum_congr rfl fun m _ ↦ by rw [aOmegaTwoColBivar_eq_aOmegaTwoBivar]


/-- Definitional unfolding of `oddPartsUpTo`. -/
theorem oddPartsUpTo_def (k : ℕ) : oddPartsUpTo k = (range (k + 1)).image (2 * · + 1) := by rfl

/-- Definitional unfolding of `restrictedParts`. -/
theorem restrictedParts_def (S : Finset ℕ) (n : ℕ) :
    restrictedParts S n = univ.filter fun p : n.Partition ↦ ∀ a ∈ p.parts, a ∈ S := by rfl

end Papers.arxiv_2202_03329
