module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malik Amir, Yang-Hui He, Kyu-Hwan Lee,
   Thomas Oliver, Eldar Sultanow, "Machine Learning Class Numbers of Real Quadratic Fields",
   arXiv:2209.09283v1 (v1), https://arxiv.org/abs/2209.09283, DOI:
   https://doi.org/10.1142/S2810939223500016. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.SymmDiff
public import Papers.arxiv_2209_09283.DedekindZeta
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import TauCeti.Data.Finset.Basic

/-!
# Counting functions, composite-index bounds, separability cost, and the bubble algorithm

This module formalizes Sections 3.1–3.5 (`\label{ss.sep}`, `\label{ss:cf}`, `\label{s:ci}`,
`\label{s:ba}`, `\label{s:visualisation}`, `\label{s:ba13}`) of Amir, He, Lee, Oliver, and
Sultanow, *Machine learning class numbers of real quadratic fields* (`arXiv:2209.09283v1`), under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2209.09283».realQuadRadicandsBelow`, `Papers.«arxiv-2209.09283».zetaTriple`,
  `Papers.«arxiv-2209.09283».countingFSet`, `Papers.«arxiv-2209.09283».countingF`,
  `Papers.«arxiv-2209.09283».realizedTriples`, `Papers.«arxiv-2209.09283».countingG`,
  `Papers.«arxiv-2209.09283».commonRealizedTriples`, `Papers.«arxiv-2209.09283».countingGInter`:
  `f_h^v`, `g_h`, `g_{i,j}` (`\eqref{eq.fhv}`, `\eqref{gh}`, `\eqref{eq.ghpqr}`, `\eqref{gij}`).
* `Papers.«arxiv-2209.09283».countingG_le_prod_divisors_add_one`,
  `Papers.«arxiv-2209.09283».countingG_le_prod_cardFactors_add_two_of_squarefree`,
  `Papers.«arxiv-2209.09283».countingG_three_five_seven_le`,
  `Papers.«arxiv-2209.09283».countingG_665_740_940_le`,
  `Papers.«arxiv-2209.09283».countingG_520_783_991_le`:
  composite-index bounds (`\eqref{eq.ghcomp}`, `\eqref{ghcompbound}`).
* `Papers.«arxiv-2209.09283».separabilityCost`, `Papers.«arxiv-2209.09283».pureBubbles`,
  `Papers.«arxiv-2209.09283».sampleCollisions`, `Papers.«arxiv-2209.09283».table3SampleRadicands`,
  `Papers.«arxiv-2209.09283».table6Best13Rows`:
  cost `C_{i,j}` (`\eqref{eq.costfunction}`), pure bubbles, collisions, and verification of
  `\label{tab:collision}`, `\label{ex665740985}`, and `\label{tab:best13}`.

## Source correspondence

* `MLCN.tex`, Section 3.1 (`\label{ss:cf}`, `\eqref{eq.fhv}`,
  `\eqref{gh}`, `\eqref{eq.ghpqr}`, `\eqref{gij}`), Section 3.2 (`\label{s:ci}`,
  `\eqref{eq.ghcomp}`), Section 3.3 (`\label{s:ba}`, `\eqref{eq.costfunction}`, `\label{e:=0}`,
  `\eqref{ghcompbound}`), Section 3.4 (`\label{s:visualisation}`, `\label{tab:collision}`,
  `\label{ex665740985}`, lines 587–630), and Section 3.5 (`\label{s:ba13}`, `\label{tab:best13}`,
  lines 667–696).

## Formalization notes

* In Section 3.2 (`\eqref{eq.ghcomp}`, line 502), `g_h(l, m, n) ≤ (Ω(l) + 2)(Ω(m) + 2)(Ω(n) + 2)`
  was derived from `\eqref{anrangerefined}` (`a_n ≤ Ω(n) + 1`). It holds unconditionally for all
  square-free `l, m, n ≥ 1` (`countingG_le_prod_cardFactors_add_two_of_squarefree`), whereas for
  non-square-free indices `a_{60}(d)` takes `7 > Ω(60) + 2 = 6` values and `g_4(60, 7, 11) ≥ 55 >
  54`; replacing `Ω(n) + 1` by `τ(n)` gives `countingG_le_prod_divisors_add_one`.
* In Section 3.3, Example 3.9 (`\label{e:=0}`, line 552), `Ω(740)` and `Ω(940)` are `4` rather than
  `3` (`ω(740) = ω(940) = 3`, see `cardFactors_example_triples`), while all three bounds in
  `\eqref{ghcompbound}` (`27`, `125`, `126`) hold unconditionally for all `X` and `h`.
* In Section 3.4, Example 3.10 (`\label{tab:collision}`, lines 595, 597, 610), rows `d = 5` and
  `d = 61` of Table 3 both have `(a_2, a_4, a_7) = (0, 1, 0)` (`h_5 = h_{61} = 1`), giving
  `sampleCollisions table3SampleRadicands 2 4 7 (0, 1, 0) = 2`, while `[2, 4, 7]` has `≤ 1`
  collision at every `v ≠ (0, 1, 0)`, zero cross-class collisions between `{5, 33, 61}` and
  `{10, 15, 65, 1309}`, and `[2, 3, 7]` has `≤ 1` collision at every vector across all seven rows.
-/

public section

namespace Papers.arxiv_2209_09283

/-! ### Section 3.1: Real-quadratic radicands and counting functions (`\label{ss:cf}`) -/

/-- Square-free integers `1 < d < X` indexing real quadratic fields below `X`. -/
noncomputable def realQuadRadicandsBelow (X : ℝ) : Finset ℕ := by
  classical exact (Finset.Ioo 1 ⌈X⌉₊).filter (fun d : ℕ ↦ Squarefree (d : ℤ))

/-- `d ∈ realQuadRadicandsBelow X` iff `1 < d`, `Squarefree (d : ℤ)`, and `(d : ℝ) < X`. -/
@[simp] theorem mem_realQuadRadicandsBelow {X : ℝ} {d : ℕ} :
    d ∈ realQuadRadicandsBelow X ↔ 1 < d ∧ Squarefree (d : ℤ) ∧ (d : ℝ) < X := by
  classical rw [realQuadRadicandsBelow, Finset.mem_filter, Finset.mem_Ioo, Nat.lt_ceil]; tauto

/-- When `X ≤ 2`, `realQuadRadicandsBelow X` is empty. -/
theorem realQuadRadicandsBelow_eq_empty_of_le_two {X : ℝ} (hX : X ≤ 2) :
    realQuadRadicandsBelow X = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro d hd; rw [mem_realQuadRadicandsBelow] at hd
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.1
  linarith

/-- Triple `(a_l, a_m, a_n)` of Dedekind zeta coefficients of `ℚ(√d)` at `(l, m, n)`. -/
@[expose] def zetaTriple (d : ℤ) (l m n : ℕ) : ℤ × ℤ × ℤ :=
  (zetaCoeffQuad d l, zetaCoeffQuad d m, zetaCoeffQuad d n)

/-- Unfolding equation for `zetaTriple`. -/
theorem zetaTriple_def (d : ℤ) (l m n : ℕ) :
    zetaTriple d l m n = (zetaCoeffQuad d l, zetaCoeffQuad d m, zetaCoeffQuad d n) := rfl

/-- Coordinatewise equality characterization for `zetaTriple`. -/
theorem zetaTriple_eq_iff {d : ℤ} {l m n : ℕ} {v : ℤ × ℤ × ℤ} :
    zetaTriple d l m n = v ↔
      zetaCoeffQuad d l = v.1 ∧ zetaCoeffQuad d m = v.2.1 ∧ zetaCoeffQuad d n = v.2.2 := by
  rcases v with ⟨v₁, v₂, v₃⟩; simp [zetaTriple_def]

/-- Square-free radicands `1 < d < X` with `h_d = h` and `(a_l, a_m, a_n) = v`. -/
noncomputable def countingFSet (X : ℝ) (h : ℕ) (v : ℤ × ℤ × ℤ) (l m n : ℕ) : Finset ℕ := by
  classical
  exact (realQuadRadicandsBelow X).filter
    (fun d : ℕ ↦ classNumberQuad (d : ℤ) = h ∧ zetaTriple (d : ℤ) l m n = v)

/-- Membership characterization for `countingFSet`. -/
@[simp] theorem mem_countingFSet {X : ℝ} {h : ℕ} {v : ℤ × ℤ × ℤ} {l m n d : ℕ} :
    d ∈ countingFSet X h v l m n ↔ 1 < d ∧ Squarefree (d : ℤ) ∧ (d : ℝ) < X ∧
      classNumberQuad (d : ℤ) = h ∧ zetaTriple (d : ℤ) l m n = v := by
  classical rw [countingFSet, Finset.mem_filter, mem_realQuadRadicandsBelow]; tauto

/-- Counting function `f_h^v(l, m, n)` for radicands `1 < d < X` with `h_d = h` and
`(a_l, a_m, a_n) = v`. -/
noncomputable def countingF (X : ℝ) (h : ℕ) (v : ℤ × ℤ × ℤ) (l m n : ℕ) : ℕ :=
  (countingFSet X h v l m n).card

/-- Unfolding equation for `countingF`. -/
theorem countingF_def (X : ℝ) (h : ℕ) (v : ℤ × ℤ × ℤ) (l m n : ℕ) :
    countingF X h v l m n = (countingFSet X h v l m n).card := by rw [countingF]

/-- `countingF X h v l m n > 0` iff some square-free `1 < d < X` has `h_d = h` and realizes `v`. -/
theorem countingF_pos_iff {X : ℝ} {h : ℕ} {v : ℤ × ℤ × ℤ} {l m n : ℕ} :
    0 < countingF X h v l m n ↔ ∃ d : ℕ, 1 < d ∧ Squarefree (d : ℤ) ∧ (d : ℝ) < X ∧
      classNumberQuad (d : ℤ) = h ∧ zetaTriple (d : ℤ) l m n = v := by
  rw [countingF_def, Finset.card_pos]; simp only [Finset.Nonempty, mem_countingFSet]

/-- `countingF X h v l m n = 0` iff no square-free `1 < d < X` with `h_d = h` realizes `v`. -/
theorem countingF_eq_zero_iff {X : ℝ} {h : ℕ} {v : ℤ × ℤ × ℤ} {l m n : ℕ} :
    countingF X h v l m n = 0 ↔ ∀ d : ℕ, 1 < d → Squarefree (d : ℤ) → (d : ℝ) < X →
      classNumberQuad (d : ℤ) = h → zetaTriple (d : ℤ) l m n ≠ v := by
  rw [countingF_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_countingFSet]; push Not; rfl

/-- `countingF` is monotone in `X`. -/
theorem countingF_mono {X Y : ℝ} (hXY : X ≤ Y) (h : ℕ) (v : ℤ × ℤ × ℤ) (l m n : ℕ) :
    countingF X h v l m n ≤ countingF Y h v l m n := by
  rw [countingF_def, countingF_def]
  exact Finset.card_le_card fun d hd ↦ by
    rw [mem_countingFSet] at hd ⊢; exact ⟨hd.1, hd.2.1, hd.2.2.1.trans_le hXY, hd.2.2.2⟩

/-- For positive indices `l, m, n`, `countingF X h v l m n = 0` if `v` has a negative entry. -/
theorem countingF_eq_zero_of_neg_coord {X : ℝ} {h : ℕ} {v : ℤ × ℤ × ℤ} {l m n : ℕ}
    (hl : l ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0) (hv : v.1 < 0 ∨ v.2.1 < 0 ∨ v.2.2 < 0) :
    countingF X h v l m n = 0 := by
  rw [countingF_eq_zero_iff]; intro d hd1 hsf _ _ heq
  have h1 := zetaCoeffQuad_nonneg hsf (by omega) hl
  have h2 := zetaCoeffQuad_nonneg hsf (by omega) hm
  have h3 := zetaCoeffQuad_nonneg hsf (by omega) hn
  rw [← heq, zetaTriple_def] at hv; dsimp only at hv; omega

/-- Coefficient triples `(a_l, a_m, a_n)` realized by square-free `1 < d < X` with `h_d = h`. -/
noncomputable def realizedTriples (X : ℝ) (h l m n : ℕ) : Finset (ℤ × ℤ × ℤ) := by
  classical
  exact ((realQuadRadicandsBelow X).filter (fun d : ℕ ↦ classNumberQuad (d : ℤ) = h)).image
    (fun d : ℕ ↦ zetaTriple (d : ℤ) l m n)

/-- A vector `v` belongs to `realizedTriples X h l m n` iff `countingF X h v l m n > 0`. -/
@[simp] theorem mem_realizedTriples_iff {X : ℝ} {h l m n : ℕ} {v : ℤ × ℤ × ℤ} :
    v ∈ realizedTriples X h l m n ↔ 0 < countingF X h v l m n := by
  classical rw [realizedTriples, Finset.mem_image, countingF_pos_iff]
  simp only [Finset.mem_filter, mem_realQuadRadicandsBelow]; tauto

/-- For positive indices, `v ∈ realizedTriples X h l m n` iff `v ∈ ℤ_{≥ 0}³` and
`countingF X h v l m n > 0`. -/
theorem mem_realizedTriples_iff_nonneg_and_countingF_pos {X : ℝ} {h l m n : ℕ}
    (hl : l ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0) {v : ℤ × ℤ × ℤ} :
    v ∈ realizedTriples X h l m n ↔
      (0 ≤ v.1 ∧ 0 ≤ v.2.1 ∧ 0 ≤ v.2.2) ∧ 0 < countingF X h v l m n := by
  rw [mem_realizedTriples_iff]; refine ⟨fun hpos ↦ ⟨?_, hpos⟩, And.right⟩
  by_contra hneg; exact hpos.ne' (countingF_eq_zero_of_neg_coord hl hm hn (by omega))

/-- Counting function `g_h(l, m, n)` counting distinct realized triples for class number `h`. -/
noncomputable def countingG (X : ℝ) (h l m n : ℕ) : ℕ := (realizedTriples X h l m n).card

/-- Unfolding equation for `countingG`. -/
theorem countingG_def (X : ℝ) (h l m n : ℕ) :
    countingG X h l m n = (realizedTriples X h l m n).card := by rw [countingG]

/-- For positive indices, `countingG X h l m n` equals `# {v ∈ ℤ_{≥ 0}³ : f_h^v(l, m, n) > 0}`. -/
theorem countingG_eq_ncard {X : ℝ} {h l m n : ℕ} (hl : l ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0) :
    countingG X h l m n = Set.ncard {v : ℤ × ℤ × ℤ |
      0 ≤ v.1 ∧ 0 ≤ v.2.1 ∧ 0 ≤ v.2.2 ∧ 0 < countingF X h v l m n} := by
  rw [countingG_def, ← Set.ncard_coe_finset]; congr 1; ext v
  rw [Finset.mem_coe, mem_realizedTriples_iff_nonneg_and_countingF_pos hl hm hn, Set.mem_ofPred]
  tauto

/-- `countingG` is monotone in `X`. -/
theorem countingG_mono {X Y : ℝ} (hXY : X ≤ Y) (h l m n : ℕ) :
    countingG X h l m n ≤ countingG Y h l m n := by
  rw [countingG_def, countingG_def]
  exact Finset.card_le_card fun v hv ↦ by
    rw [mem_realizedTriples_iff] at hv ⊢; exact hv.trans_le (countingF_mono hXY h v l m n)

private lemma countingG_le_card_mul_of_mem {X : ℝ} {h l m n : ℕ} {S₁ S₂ S₃ : Finset ℤ}
    (h₁ : ∀ d : ℕ, 1 < d → Squarefree (d : ℤ) → zetaCoeffQuad d l ∈ S₁)
    (h₂ : ∀ d : ℕ, 1 < d → Squarefree (d : ℤ) → zetaCoeffQuad d m ∈ S₂)
    (h₃ : ∀ d : ℕ, 1 < d → Squarefree (d : ℤ) → zetaCoeffQuad d n ∈ S₃) :
    countingG X h l m n ≤ S₁.card * S₂.card * S₃.card := by
  have hsub : realizedTriples X h l m n ⊆ S₁ ×ˢ S₂ ×ˢ S₃ := fun v hv ↦ by
    rw [mem_realizedTriples_iff, countingF_pos_iff] at hv
    obtain ⟨d, hd1, hsf, _, _, rfl⟩ := hv
    exact Finset.mk_mem_product (h₁ d hd1 hsf) (Finset.mk_mem_product (h₂ d hd1 hsf) (h₃ d hd1 hsf))
  rw [countingG_def, mul_assoc]; simpa [Finset.card_product] using Finset.card_le_card hsub

/-- For prime indices `p, q, r`, every realized triple lies in `{0, 1, 2}³`. -/
theorem realizedTriples_prime_subset (X : ℝ) (h : ℕ) {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    realizedTriples X h p q r ⊆
      ({0, 1, 2} : Finset ℤ) ×ˢ ({0, 1, 2} : Finset ℤ) ×ˢ ({0, 1, 2} : Finset ℤ) := fun v hv ↦ by
  rw [mem_realizedTriples_iff, countingF_pos_iff] at hv; obtain ⟨d, _, _, _, _, rfl⟩ := hv
  exact Finset.mk_mem_product (zetaCoeffQuad_prime_mem d hp)
    (Finset.mk_mem_product (zetaCoeffQuad_prime_mem d hq) (zetaCoeffQuad_prime_mem d hr))

/-- Prime-triple upper bound `g_h(p, q, r) ≤ 27`. -/
theorem countingG_prime_le_twenty_seven (X : ℝ) (h : ℕ) {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) : countingG X h p q r ≤ 27 :=
  (countingG_le_card_mul_of_mem (fun d _ _ ↦ zetaCoeffQuad_prime_mem d hp)
    (fun d _ _ ↦ zetaCoeffQuad_prime_mem d hq)
    (fun d _ _ ↦ zetaCoeffQuad_prime_mem d hr)).trans_eq (by decide)

/-- Coefficient triples realized by both class number `i` and class number `j` below `X`. -/
noncomputable def commonRealizedTriples (X : ℝ) (i j l m n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  realizedTriples X i l m n ∩ realizedTriples X j l m n

/-- Unfolding equation for `commonRealizedTriples`. -/
theorem commonRealizedTriples_def (X : ℝ) (i j l m n : ℕ) :
    commonRealizedTriples X i j l m n = realizedTriples X i l m n ∩ realizedTriples X j l m n := by
  rw [commonRealizedTriples]

/-- Membership in `commonRealizedTriples` iff `countingF` is positive for both `i` and `j`. -/
@[simp] theorem mem_commonRealizedTriples_iff {X : ℝ} {i j l m n : ℕ} {v : ℤ × ℤ × ℤ} :
    v ∈ commonRealizedTriples X i j l m n ↔
      0 < countingF X i v l m n ∧ 0 < countingF X j v l m n := by
  rw [commonRealizedTriples_def, Finset.mem_inter, mem_realizedTriples_iff, mem_realizedTriples_iff]

/-- Joint counting function `g_{i,j}(l, m, n)` counting triples realized by both `i` and `j`. -/
noncomputable def countingGInter (X : ℝ) (i j l m n : ℕ) : ℕ :=
  (commonRealizedTriples X i j l m n).card

/-- Unfolding equation for `countingGInter`. -/
theorem countingGInter_def (X : ℝ) (i j l m n : ℕ) :
    countingGInter X i j l m n = (commonRealizedTriples X i j l m n).card := by rw [countingGInter]

/-- For positive indices, `countingGInter` equals
`# {v ∈ ℤ_{≥ 0}³ : f_i^v(l, m, n) > 0 ∧ f_j^v(l, m, n) > 0}`. -/
theorem countingGInter_eq_ncard {X : ℝ} {i j l m n : ℕ}
    (hl : l ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0) :
    countingGInter X i j l m n = Set.ncard {v : ℤ × ℤ × ℤ |
      0 ≤ v.1 ∧ 0 ≤ v.2.1 ∧ 0 ≤ v.2.2 ∧
        0 < countingF X i v l m n ∧ 0 < countingF X j v l m n} := by
  rw [countingGInter_def, ← Set.ncard_coe_finset]; congr 1; ext v
  rw [Finset.mem_coe, commonRealizedTriples_def, Finset.mem_inter,
    mem_realizedTriples_iff_nonneg_and_countingF_pos hl hm hn, mem_realizedTriples_iff,
    Set.mem_ofPred]; tauto

/-- Symmetry of `countingGInter` in `i` and `j`. -/
theorem countingGInter_comm (X : ℝ) (i j l m n : ℕ) :
    countingGInter X i j l m n = countingGInter X j i l m n := by
  rw [countingGInter_def, countingGInter_def, commonRealizedTriples_def,
    commonRealizedTriples_def, Finset.inter_comm]

/-- `g_{i,j}(l, m, n) ≤ min(g_i(l, m, n), g_j(l, m, n))`. -/
theorem countingGInter_le_min (X : ℝ) (i j l m n : ℕ) :
    countingGInter X i j l m n ≤ min (countingG X i l m n) (countingG X j l m n) := by
  rw [le_min_iff, countingGInter_def, commonRealizedTriples_def, countingG_def, countingG_def]
  exact ⟨Finset.card_le_card Finset.inter_subset_left,
    Finset.card_le_card Finset.inter_subset_right⟩

/-! ### Section 3.2 & Example 3.9: Composite-index bounds (`\label{s:ci}`, `\label{e:=0}`) -/

private def nonnegUpTo (k : ℕ) : Finset ℤ := (Finset.range (k + 1)).image (Nat.cast : ℕ → ℤ)

/-- General divisor-count upper bound `g_h(l, m, n) ≤ (τ(l) + 1)(τ(m) + 1)(τ(n) + 1)`. -/
theorem countingG_le_prod_divisors_add_one (X : ℝ) (h : ℕ) {l m n : ℕ}
    (hl : l ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0) :
    countingG X h l m n ≤
      (l.divisors.card + 1) * (m.divisors.card + 1) * (n.divisors.card + 1) := by
  have hmem : ∀ {k : ℕ}, k ≠ 0 → ∀ d : ℕ, 1 < d → Squarefree (d : ℤ) →
      zetaCoeffQuad d k ∈ nonnegUpTo k.divisors.card := fun {k} hk d hd1 hsf ↦ by
    have h0 := zetaCoeffQuad_nonneg hsf (by omega) hk
    have hle := zetaCoeffQuad_le_card_divisors d k
    exact Finset.mem_image.mpr
      ⟨(zetaCoeffQuad d k).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  have hcard : ∀ k : ℕ, (nonnegUpTo k).card ≤ k + 1 := fun k ↦
    Finset.card_image_le.trans_eq (Finset.card_range _)
  exact (countingG_le_card_mul_of_mem (hmem hl) (hmem hm) (hmem hn)).trans
    (Nat.mul_le_mul (Nat.mul_le_mul (hcard _) (hcard _)) (hcard _))

private def squarefreeZetaValues (k : ℕ) : Finset ℤ :=
  insert 0 ((Finset.range (ArithmeticFunction.cardFactors k + 1)).image (fun i ↦ (2 : ℤ) ^ i))

private lemma zetaCoeffQuad_mem_squarefreeZetaValues (d : ℤ) :
    ∀ k : ℕ, Squarefree k → zetaCoeffQuad d k ∈ squarefreeZetaValues k := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hsf
    rcases eq_or_ne k 0 with rfl | hk0; · exact absurd rfl hsf.ne_zero
    rcases eq_or_ne k 1 with rfl | hk1
    · rw [zetaCoeffQuad_one, squarefreeZetaValues, Finset.mem_insert]
      exact Or.inr (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), pow_zero 2⟩)
    have hp : k.minFac.Prime := Nat.minFac_prime hk1
    obtain ⟨q, hkq⟩ := Nat.minFac_dvd k; set p := k.minFac
    have hq_sf : Squarefree q := by rw [hkq] at hsf; exact hsf.squarefree_of_dvd (dvd_mul_left q p)
    have hq0 : q ≠ 0 := hq_sf.ne_zero
    have hcop : p.Coprime q := hp.coprime_iff_not_dvd.mpr fun ⟨r, hr⟩ ↦ by
      rw [hr, ← mul_assoc] at hkq; rw [hkq] at hsf
      exact hp.ne_one (Nat.isUnit_iff.mp (hsf p ⟨r, rfl⟩))
    have hmem_q := ih q (hkq ▸ lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hq0) hp.one_lt) hq_sf
    have hcard : ArithmeticFunction.cardFactors (p * q) = 1 + ArithmeticFunction.cardFactors q := by
      rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hq0,
        ArithmeticFunction.cardFactors_apply_prime hp]
    rw [hkq, zetaCoeffQuad_mul_of_coprime d hcop, squarefreeZetaValues, hcard, Finset.mem_insert]
    rw [squarefreeZetaValues, Finset.mem_insert, Finset.mem_image] at hmem_q
    have hp_cases : zetaCoeffQuad d p = 0 ∨ zetaCoeffQuad d p = 1 ∨ zetaCoeffQuad d p = 2 := by
      simpa using zetaCoeffQuad_prime_mem d hp
    rcases hp_cases with hp0 | hp1 | hp2
    · left; simp [hp0]
    · rcases hmem_q with hq0' | ⟨i, hi, hqi⟩
      · left; simp [hq0']
      · right; rw [hp1, one_mul, ← hqi, Finset.mem_image]
        exact ⟨i, Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega), rfl⟩
    · rcases hmem_q with hq0' | ⟨i, hi, hqi⟩
      · left; simp [hq0']
      · right; rw [hp2, ← hqi, ← pow_succ', Finset.mem_image]
        exact ⟨i + 1, Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega), rfl⟩

/-- For square-free indices `l, m, n`, `g_h(l, m, n) ≤ (Ω(l) + 2)(Ω(m) + 2)(Ω(n) + 2)`. -/
theorem countingG_le_prod_cardFactors_add_two_of_squarefree (X : ℝ) (h : ℕ) {l m n : ℕ}
    (hl : Squarefree l) (hm : Squarefree m) (hn : Squarefree n) :
    countingG X h l m n ≤ (ArithmeticFunction.cardFactors l + 2) *
      (ArithmeticFunction.cardFactors m + 2) * (ArithmeticFunction.cardFactors n + 2) := by
  have hcard : ∀ k : ℕ, (squarefreeZetaValues k).card ≤ ArithmeticFunction.cardFactors k + 2 :=
    fun k ↦ (Finset.card_insert_le _ _).trans
      ((Nat.add_le_add_right Finset.card_image_le 1).trans_eq (by rw [Finset.card_range]))
  exact (countingG_le_card_mul_of_mem
    (fun d _ _ ↦ zetaCoeffQuad_mem_squarefreeZetaValues d l hl)
    (fun d _ _ ↦ zetaCoeffQuad_mem_squarefreeZetaValues d m hm)
    (fun d _ _ ↦ zetaCoeffQuad_mem_squarefreeZetaValues d n hn)).trans
    (Nat.mul_le_mul (Nat.mul_le_mul (hcard l) (hcard m)) (hcard n))

/-- For any prime `p`, the prime-cube coefficient satisfies `a_{p^3} ∈ {0, 1, 4}`. -/
theorem zetaCoeffQuad_prime_cube_mem (d : ℤ) {p : ℕ} (hp : p.Prime) :
    zetaCoeffQuad d (p ^ 3) ∈ ({0, 1, 4} : Finset ℤ) := by
  rw [zetaCoeffQuad_prime_pow d hp 3, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  rcases TauCeti.kroneckerSym_trichotomy (quadDisc d) p with h | h | h <;> simp [h]

/-- Exact prime-factor-with-multiplicity counts `Ω` for `(665, 740, 940)` and `(520, 783, 991)`. -/
theorem cardFactors_example_triples :
    ArithmeticFunction.cardFactors 665 = 3 ∧ ArithmeticFunction.cardFactors 740 = 4 ∧
      ArithmeticFunction.cardFactors 940 = 4 ∧ ArithmeticFunction.cardFactors 520 = 5 ∧
      ArithmeticFunction.cardFactors 783 = 4 ∧ ArithmeticFunction.cardFactors 991 = 1 := by
  have hm := @ArithmeticFunction.cardFactors_mul
  have hp := @ArithmeticFunction.cardFactors_apply_prime
  have hpp := @ArithmeticFunction.cardFactors_apply_prime_pow
  refine ⟨?_, ?_, ?_, ?_, ?_, hp (by norm_num)⟩
  · rw [show (665 : ℕ) = 5 * (7 * 19) by norm_num, hm (by norm_num) (by norm_num),
      hm (by norm_num) (by norm_num), hp (by norm_num), hp (by norm_num), hp (by norm_num)]
  · rw [show (740 : ℕ) = 2 ^ 2 * (5 * 37) by norm_num, hm (by norm_num) (by norm_num),
      hm (by norm_num) (by norm_num), hpp (by norm_num), hp (by norm_num), hp (by norm_num)]
  · rw [show (940 : ℕ) = 2 ^ 2 * (5 * 47) by norm_num, hm (by norm_num) (by norm_num),
      hm (by norm_num) (by norm_num), hpp (by norm_num), hp (by norm_num), hp (by norm_num)]
  · rw [show (520 : ℕ) = 2 ^ 3 * (5 * 13) by norm_num, hm (by norm_num) (by norm_num),
      hm (by norm_num) (by norm_num), hpp (by norm_num), hp (by norm_num), hp (by norm_num)]
  · rw [show (783 : ℕ) = 3 ^ 3 * 29 by norm_num, hm (by norm_num) (by norm_num),
      hpp (by norm_num), hp (by norm_num)]

/-- Unconditional upper bound `g_h(3, 5, 7) ≤ 27`. -/
theorem countingG_three_five_seven_le (X : ℝ) (h : ℕ) : countingG X h 3 5 7 ≤ 27 :=
  countingG_prime_le_twenty_seven X h (by norm_num) (by norm_num) (by norm_num)

private def pairs740_940 : Finset (ℤ × ℤ) :=
  (({1, 3} : Finset ℤ) ×ˢ ({0, 1, 2} : Finset ℤ) ×ˢ ({0, 1, 2} : Finset ℤ)).image
    (fun t ↦ (t.1 * t.2.1, t.1 * t.2.2))

private def pairs740_940_two : Finset (ℤ × ℤ) := pairs740_940.image (fun p ↦ (2 * p.1, 2 * p.2))

/-- Unconditional upper bound `g_h(665, 740, 940) ≤ 125`. -/
theorem countingG_665_740_940_le (X : ℝ) (h : ℕ) : countingG X h 665 740 940 ≤ 125 := by
  set A : Finset (ℤ × ℤ × ℤ) := ({0, 1, 2, 4} : Finset ℤ) ×ˢ pairs740_940
  set B : Finset (ℤ × ℤ × ℤ) := ({0, 2, 4, 8} : Finset ℤ) ×ˢ pairs740_940_two
  have hsub : realizedTriples X h 665 740 940 ⊆ A ∪ B := fun v hv ↦ by
    rw [mem_realizedTriples_iff, countingF_pos_iff] at hv; obtain ⟨d, _, _, _, _, rfl⟩ := hv
    have h665 : zetaCoeffQuad d 665 =
        zetaCoeffQuad d 5 * (zetaCoeffQuad d 7 * zetaCoeffQuad d 19) := by
      rw [show (665 : ℕ) = 5 * (7 * 19) by norm_num, zetaCoeffQuad_mul_of_coprime d (by norm_num),
        zetaCoeffQuad_mul_of_coprime d (by norm_num)]
    have h740 : zetaCoeffQuad d 740 =
        zetaCoeffQuad d 5 * (zetaCoeffQuad d (2 ^ 2) * zetaCoeffQuad d 37) := by
      rw [show (740 : ℕ) = 2 ^ 2 * (5 * 37) by norm_num,
        zetaCoeffQuad_mul_of_coprime d (by norm_num),
        zetaCoeffQuad_mul_of_coprime d (by norm_num)]; ring
    have h940 : zetaCoeffQuad d 940 =
        zetaCoeffQuad d 5 * (zetaCoeffQuad d (2 ^ 2) * zetaCoeffQuad d 47) := by
      rw [show (940 : ℕ) = 2 ^ 2 * (5 * 47) by norm_num,
        zetaCoeffQuad_mul_of_coprime d (by norm_num),
        zetaCoeffQuad_mul_of_coprime d (by norm_num)]; ring
    have ha719 : zetaCoeffQuad d 7 * zetaCoeffQuad d 19 ∈ ({0, 1, 2, 4} : Finset ℤ) := by
      rw [← zetaCoeffQuad_mul_of_coprime d (by norm_num : (7 : ℕ).Coprime 19)]
      exact zetaCoeffQuad_prime_mul_prime_mem d (by norm_num) (by norm_num) (by norm_num)
    have hpairs : (zetaCoeffQuad d (2 ^ 2) * zetaCoeffQuad d 37,
        zetaCoeffQuad d (2 ^ 2) * zetaCoeffQuad d 47) ∈ pairs740_940 :=
      Finset.mem_image.mpr ⟨(zetaCoeffQuad d (2 ^ 2), zetaCoeffQuad d 37, zetaCoeffQuad d 47),
        Finset.mk_mem_product (zetaCoeffQuad_prime_sq_mem d (by norm_num))
          (Finset.mk_mem_product (zetaCoeffQuad_prime_mem d (by norm_num))
            (zetaCoeffQuad_prime_mem d (by norm_num))), rfl⟩
    have ha5 : zetaCoeffQuad d 5 = 0 ∨ zetaCoeffQuad d 5 = 1 ∨ zetaCoeffQuad d 5 = 2 := by
      simpa using zetaCoeffQuad_prime_mem d (by norm_num : (5 : ℕ).Prime)
    rw [zetaTriple_def, h665, h740, h940, Finset.mem_union]
    rcases ha5 with h0 | h1 | h2
    · left; rw [h0]; simp only [zero_mul]; exact Finset.mk_mem_product (by decide) (by decide)
    · left; rw [h1]; simp only [one_mul]; exact Finset.mk_mem_product ha719 hpairs
    · right; rw [h2]
      have hw : zetaCoeffQuad d 7 * zetaCoeffQuad d 19 = 0 ∨
          zetaCoeffQuad d 7 * zetaCoeffQuad d 19 = 1 ∨
          zetaCoeffQuad d 7 * zetaCoeffQuad d 19 = 2 ∨
          zetaCoeffQuad d 7 * zetaCoeffQuad d 19 = 4 := by simpa using ha719
      have h2w : 2 * (zetaCoeffQuad d 7 * zetaCoeffQuad d 19) ∈ ({0, 2, 4, 8} : Finset ℤ) := by
        rcases hw with hw | hw | hw | hw <;> simp [hw]
      exact Finset.mk_mem_product h2w (Finset.mem_image.mpr ⟨_, hpairs, rfl⟩)
  have hA : A.card = 4 * 17 := by
    rw [Finset.card_product]; exact congrArg₂ (· * ·) (by decide) (by decide)
  have hB : B.card = 4 * 17 := by
    rw [Finset.card_product]; exact congrArg₂ (· * ·) (by decide) (by decide)
  have hinter : 3 * 7 ≤ (A ∩ B).card := le_trans
    (by rw [Finset.card_product]; exact Nat.mul_le_mul (by decide) (by decide))
    (Finset.card_le_card (s := ({0, 2, 4} : Finset ℤ) ×ˢ (pairs740_940 ∩ pairs740_940_two))
      fun x hx ↦ by
      rw [Finset.mem_product, Finset.mem_inter] at hx
      have hc : x.1 = 0 ∨ x.1 = 2 ∨ x.1 = 4 := by simpa using hx.1
      have hx1 : x.1 ∈ ({0, 1, 2, 4} : Finset ℤ) ∧ x.1 ∈ ({0, 2, 4, 8} : Finset ℤ) := by
        rcases hc with hc | hc | hc <;> simp [hc]
      exact Finset.mem_inter.mpr ⟨Finset.mk_mem_product hx1.1 hx.2.1,
        Finset.mk_mem_product hx1.2 hx.2.2⟩)
  have hunion := Finset.card_union_add_card_inter A B
  have hle := Finset.card_le_card hsub
  rw [countingG_def]; omega

private def prodFinset (A B : Finset ℤ) : Finset ℤ := (A ×ˢ B).image (fun p ↦ p.1 * p.2)

/-- Unconditional upper bound `g_h(520, 783, 991) ≤ 126`. -/
theorem countingG_520_783_991_le (X : ℝ) (h : ℕ) : countingG X h 520 783 991 ≤ 126 := by
  have h520 : ∀ d : ℕ, 1 < d → Squarefree (d : ℤ) →
      zetaCoeffQuad d 520 ∈ prodFinset {0, 1, 4} {0, 1, 2, 4} := fun d _ _ ↦ by
    rw [show (520 : ℕ) = 2 ^ 3 * (5 * 13) by norm_num, zetaCoeffQuad_mul_of_coprime d (by norm_num)]
    exact Finset.mem_image.mpr ⟨(zetaCoeffQuad d (2 ^ 3), zetaCoeffQuad d (5 * 13)),
      Finset.mk_mem_product (zetaCoeffQuad_prime_cube_mem d (by norm_num))
        (zetaCoeffQuad_prime_mul_prime_mem d (by norm_num) (by norm_num) (by norm_num)), rfl⟩
  have h783 : ∀ d : ℕ, 1 < d → Squarefree (d : ℤ) →
      zetaCoeffQuad d 783 ∈ prodFinset {0, 1, 4} {0, 1, 2} := fun d _ _ ↦ by
    rw [show (783 : ℕ) = 3 ^ 3 * 29 by norm_num, zetaCoeffQuad_mul_of_coprime d (by norm_num)]
    exact Finset.mem_image.mpr ⟨(zetaCoeffQuad d (3 ^ 3), zetaCoeffQuad d 29),
      Finset.mk_mem_product (zetaCoeffQuad_prime_cube_mem d (by norm_num))
        (zetaCoeffQuad_prime_mem d (by norm_num)), rfl⟩
  have h1 : (prodFinset {0, 1, 4} {0, 1, 2, 4}).card ≤ 6 := by decide
  have h2 : (prodFinset {0, 1, 4} {0, 1, 2}).card ≤ 5 := by decide
  have h3 : ({0, 1, 2} : Finset ℤ).card ≤ 3 := by decide
  exact ((countingG_le_card_mul_of_mem h520 h783
    (fun d _ _ ↦ zetaCoeffQuad_prime_mem d (by norm_num))).trans
    (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)).trans (by omega)

/-! ### Sections 3.3 & 3.4: Separability cost, pure bubbles, and symmetric difference -/

/-- Separability cost `C_{i,j}(l, m, n) = g_{i,j} / (g_i + g_j - 2 g_{i,j})`. -/
noncomputable def separabilityCost (X : ℝ) (i j l m n : ℕ) : ℝ :=
  (countingGInter X i j l m n : ℝ) /
    ((countingG X i l m n : ℝ) + (countingG X j l m n : ℝ) - 2 * (countingGInter X i j l m n : ℝ))

/-- Unfolding equation for `separabilityCost`. -/
theorem separabilityCost_def (X : ℝ) (i j l m n : ℕ) :
    separabilityCost X i j l m n = (countingGInter X i j l m n : ℝ) /
      ((countingG X i l m n : ℝ) + (countingG X j l m n : ℝ) -
        2 * (countingGInter X i j l m n : ℝ)) := by rw [separabilityCost]

/-- Pure class-`i` bubbles relative to class `j`: triples realized by `i` and not by `j`. -/
noncomputable def pureBubbles (X : ℝ) (i j l m n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  realizedTriples X i l m n \ realizedTriples X j l m n

/-- Unfolding equation for `pureBubbles`. -/
theorem pureBubbles_def (X : ℝ) (i j l m n : ℕ) :
    pureBubbles X i j l m n = realizedTriples X i l m n \ realizedTriples X j l m n := by
  rw [pureBubbles]

/-- Membership in `pureBubbles`: `countingF X i v l m n > 0` and `countingF X j v l m n = 0`. -/
@[simp] theorem mem_pureBubbles_iff {X : ℝ} {i j l m n : ℕ} {v : ℤ × ℤ × ℤ} :
    v ∈ pureBubbles X i j l m n ↔ 0 < countingF X i v l m n ∧ countingF X j v l m n = 0 := by
  rw [pureBubbles_def, Finset.mem_sdiff, mem_realizedTriples_iff, mem_realizedTriples_iff,
    Nat.not_lt, Nat.le_zero]

/-- The number of pure class-`i` bubbles relative to `j` is `g_i(l, m, n) - g_{i,j}(l, m, n)`. -/
theorem card_pureBubbles (X : ℝ) (i j l m n : ℕ) :
    (pureBubbles X i j l m n).card = countingG X i l m n - countingGInter X i j l m n := by
  rw [pureBubbles_def, Finset.card_sdiff, countingG_def, countingGInter_comm, countingGInter_def,
    commonRealizedTriples_def]

/-- `pureBubbles X i j l m n = ∅` iff `g_i(l, m, n) = g_{i,j}(l, m, n)`. -/
theorem pureBubbles_eq_empty_iff (X : ℝ) (i j l m n : ℕ) :
    pureBubbles X i j l m n = ∅ ↔ countingG X i l m n = countingGInter X i j l m n := by
  rw [← Finset.card_eq_zero, card_pureBubbles, Nat.sub_eq_zero_iff_le]
  have hle := (countingGInter_le_min X i j l m n).trans (min_le_left _ _); omega

/-- Symmetric-difference cardinality formula over `ℝ` for `realizedTriples`. -/
theorem card_symmDiff_realizedTriples (X : ℝ) (i j l m n : ℕ) :
    ((symmDiff (realizedTriples X i l m n) (realizedTriples X j l m n)).card : ℝ) =
      (countingG X i l m n : ℝ) + (countingG X j l m n : ℝ) -
        2 * (countingGInter X i j l m n : ℝ) := by
  have hnat : (symmDiff (realizedTriples X i l m n) (realizedTriples X j l m n)).card +
      2 * countingGInter X i j l m n = countingG X i l m n + countingG X j l m n := by
    simpa [countingGInter_def, commonRealizedTriples_def, countingG_def] using
      Finset.card_symmDiff_add_two_mul_card_inter
        (realizedTriples X i l m n) (realizedTriples X j l m n)
  have hreal : ((symmDiff (realizedTriples X i l m n) (realizedTriples X j l m n)).card : ℝ) +
      2 * (countingGInter X i j l m n : ℝ) =
      (countingG X i l m n : ℝ) + (countingG X j l m n : ℝ) := by exact_mod_cast hnat
  linarith

/-- `separabilityCost` as the ratio of intersection size over symmetric-difference size. -/
theorem separabilityCost_eq_card_inter_div_card_symmDiff (X : ℝ) (i j l m n : ℕ) :
    separabilityCost X i j l m n = ((commonRealizedTriples X i j l m n).card : ℝ) /
      ((symmDiff (realizedTriples X i l m n) (realizedTriples X j l m n)).card : ℝ) := by
  rw [separabilityCost_def, ← card_symmDiff_realizedTriples, countingGInter_def]

/-- Symmetry of `separabilityCost` in `i` and `j`. -/
theorem separabilityCost_comm (X : ℝ) (i j l m n : ℕ) :
    separabilityCost X i j l m n = separabilityCost X j i l m n := by
  rw [separabilityCost_eq_card_inter_div_card_symmDiff,
    separabilityCost_eq_card_inter_div_card_symmDiff, ← countingGInter_def, countingGInter_comm,
    countingGInter_def, symmDiff_comm]

/-- Nonnegativity of `separabilityCost`. -/
theorem separabilityCost_nonneg (X : ℝ) (i j l m n : ℕ) : 0 ≤ separabilityCost X i j l m n := by
  rw [separabilityCost_eq_card_inter_div_card_symmDiff]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `countingGInter` vanishes iff no vector `v` has positive `countingF` for both `i` and `j`. -/
theorem countingGInter_eq_zero_iff (X : ℝ) (i j l m n : ℕ) :
    countingGInter X i j l m n = 0 ↔
      ∀ v : ℤ × ℤ × ℤ, ¬ (0 < countingF X i v l m n ∧ 0 < countingF X j v l m n) := by
  rw [countingGInter_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_commonRealizedTriples_iff]

/-- When the realized-triple sets differ, `separabilityCost = 0 ↔ countingGInter = 0`. -/
theorem separabilityCost_eq_zero_iff {X : ℝ} {i j l m n : ℕ}
    (hne : realizedTriples X i l m n ≠ realizedTriples X j l m n) :
    separabilityCost X i j l m n = 0 ↔ countingGInter X i j l m n = 0 := by
  rw [separabilityCost_eq_card_inter_div_card_symmDiff, ← countingGInter_def]
  have hsd_ne : symmDiff (realizedTriples X i l m n) (realizedTriples X j l m n) ≠ ∅ :=
    fun h ↦ hne (symmDiff_eq_bot.mp h)
  have hsd_pos :
      (0 : ℝ) < ((symmDiff (realizedTriples X i l m n) (realizedTriples X j l m n)).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hsd_ne))
  rw [div_eq_zero_iff, or_iff_left hsd_pos.ne', Nat.cast_eq_zero]

/-- When the realized-triple sets differ, `separabilityCost = 0` iff every vector corresponds to at
most one of `i` and `j`. -/
theorem separabilityCost_eq_zero_iff_disjoint_countingF {X : ℝ} {i j l m n : ℕ}
    (hne : realizedTriples X i l m n ≠ realizedTriples X j l m n) :
    separabilityCost X i j l m n = 0 ↔
      ∀ v : ℤ × ℤ × ℤ, ¬ (0 < countingF X i v l m n ∧ 0 < countingF X j v l m n) := by
  rw [separabilityCost_eq_zero_iff hne, countingGInter_eq_zero_iff]

/-! ### Section 3.4: Sample collision counts and Table 3 (`\label{tab:collision}`) -/

/-- Number of rows `d` in a finite sample `S` with `(a_l, a_m, a_n) = v`. -/
def sampleCollisions (S : Finset ℕ) (l m n : ℕ) (v : ℤ × ℤ × ℤ) : ℕ :=
  (S.filter (fun d : ℕ ↦ zetaTriple (d : ℤ) l m n = v)).card

/-- Unfolding equation for `sampleCollisions`. -/
theorem sampleCollisions_def (S : Finset ℕ) (l m n : ℕ) (v : ℤ × ℤ × ℤ) :
    sampleCollisions S l m n v = (S.filter (fun d : ℕ ↦ zetaTriple (d : ℤ) l m n = v)).card := by
  rw [sampleCollisions]

/-- Every vector has `sampleCollisions S l m n v ≤ 1` iff `d ↦ zetaTriple d l m n` is injective on
`S`. -/
theorem forall_sampleCollisions_le_one_iff_injOn {S : Finset ℕ} {l m n : ℕ} :
    (∀ v : ℤ × ℤ × ℤ, sampleCollisions S l m n v ≤ 1) ↔
      Set.InjOn (fun d : ℕ ↦ zetaTriple (d : ℤ) l m n) S := by
  refine ⟨fun h d₁ hd₁ d₂ hd₂ heq ↦ ?_, fun hinj v ↦ ?_⟩
  · have hle := h (zetaTriple (d₁ : ℤ) l m n); rw [sampleCollisions_def, Finset.card_le_one] at hle
    exact hle d₁ (Finset.mem_filter.mpr ⟨hd₁, rfl⟩) d₂ (Finset.mem_filter.mpr ⟨hd₂, heq.symm⟩)
  · rw [sampleCollisions_def, Finset.card_le_one]; intro d₁ hd₁ d₂ hd₂
    rw [Finset.mem_filter] at hd₁ hd₂; exact hinj hd₁.1 hd₂.1 (hd₁.2.trans hd₂.2.symm)

/-- The seven sample radicands `{5, 33, 61, 10, 15, 65, 1309}`. -/
@[expose] def table3SampleRadicands : Finset ℕ := {5, 33, 61, 10, 15, 65, 1309}

/-- Unfolding equation for `table3SampleRadicands`. -/
theorem table3SampleRadicands_def :
    table3SampleRadicands = {5, 33, 61, 10, 15, 65, 1309} := rfl

/-- Feature row `(a_1, a_2, a_3, a_4, a_5, a_7)` of Dedekind zeta coefficients for `ℚ(√d)`. -/
@[expose] def zetaFeatureRow (d : ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  (zetaCoeffQuad d 1, zetaCoeffQuad d 2, zetaCoeffQuad d 3,
   zetaCoeffQuad d 4, zetaCoeffQuad d 5, zetaCoeffQuad d 7)

private def chi8Int (D : ℤ) : ℤ :=
  if D % 2 = 0 then 0 else if D % 8 = 1 ∨ D % 8 = 7 then 1 else -1

/-- Exact `(a_1, a_2, a_3, a_4, a_5, a_7)` values for all seven rows of `table3SampleRadicands`. -/
theorem zetaFeatureRow_table3 :
    zetaFeatureRow 5 = (1, 0, 0, 1, 1, 0) ∧ zetaFeatureRow 33 = (1, 2, 1, 3, 0, 0) ∧
      zetaFeatureRow 61 = (1, 0, 2, 1, 2, 0) ∧ zetaFeatureRow 10 = (1, 1, 2, 1, 1, 0) ∧
      zetaFeatureRow 15 = (1, 1, 1, 1, 1, 2) ∧ zetaFeatureRow 65 = (1, 2, 0, 3, 1, 2) ∧
      zetaFeatureRow 1309 = (1, 0, 2, 1, 2, 1) := by
  have heval : ∀ d : ℤ, zetaFeatureRow d =
      (1, 1 + chi8Int (quadDisc d), 1 + jacobiSym (quadDisc d) 3,
       1 + chi8Int (quadDisc d) + chi8Int (quadDisc d) ^ 2,
       1 + jacobiSym (quadDisc d) 5, 1 + jacobiSym (quadDisc d) 7) := fun d ↦ by
    rw [zetaFeatureRow, zetaCoeffQuad_one, zetaCoeffQuad_prime d Nat.prime_two,
      show (4 : ℕ) = 2 ^ 2 by rfl, zetaCoeffQuad_prime_sq d Nat.prime_two, Nat.cast_two,
      TauCeti.kroneckerSym_two_right, ZMod.χ₈_int_eq_if_mod_eight, chi8Int,
      zetaCoeffQuad_prime d (by norm_num), TauCeti.kroneckerSym_eq_jacobiSym _ (by decide),
      zetaCoeffQuad_prime d (by norm_num), TauCeti.kroneckerSym_eq_jacobiSym _ (by decide),
      zetaCoeffQuad_prime d (by norm_num), TauCeti.kroneckerSym_eq_jacobiSym _ (by decide)]
  simp only [heval, chi8Int, quadDisc_def]; norm_num

private def table3Coeff (d i : ℕ) : ℤ :=
  match d, i with
  | 5, 1 => 1 | 5, 4 => 1 | 5, 5 => 1
  | 33, 1 => 1 | 33, 2 => 2 | 33, 3 => 1 | 33, 4 => 3
  | 61, 1 => 1 | 61, 3 => 2 | 61, 4 => 1 | 61, 5 => 2
  | 10, 1 => 1 | 10, 2 => 1 | 10, 3 => 2 | 10, 4 => 1 | 10, 5 => 1
  | 15, 1 => 1 | 15, 2 => 1 | 15, 3 => 1 | 15, 4 => 1 | 15, 5 => 1 | 15, 7 => 2
  | 65, 1 => 1 | 65, 2 => 2 | 65, 4 => 3 | 65, 5 => 1 | 65, 7 => 2
  | 1309, 1 => 1 | 1309, 3 => 2 | 1309, 4 => 1 | 1309, 5 => 2 | 1309, 7 => 1
  | _, _ => 0

private lemma zetaTriple_eq_table3Coeff {d l m n : ℕ} (hd : d ∈ table3SampleRadicands)
    (hl : l ∈ ({1, 2, 3, 4, 5, 7} : Finset ℕ)) (hm : m ∈ ({1, 2, 3, 4, 5, 7} : Finset ℕ))
    (hn : n ∈ ({1, 2, 3, 4, 5, 7} : Finset ℕ)) :
    zetaTriple (d : ℤ) l m n = (table3Coeff d l, table3Coeff d m, table3Coeff d n) := by
  have hrows := zetaFeatureRow_table3
  have hc : ∀ k ∈ ({1, 2, 3, 4, 5, 7} : Finset ℕ), zetaCoeffQuad d k = table3Coeff d k := by
    intro k hk
    simp only [table3SampleRadicands_def, Finset.mem_insert, Finset.mem_singleton] at hd hk
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [zetaFeatureRow, table3Coeff]
  rw [zetaTriple_def, hc l hl, hc m hm, hc n hn]

private lemma sampleCollisions_table3_eq_filter {l m n : ℕ}
    (hl : l ∈ ({1, 2, 3, 4, 5, 7} : Finset ℕ)) (hm : m ∈ ({1, 2, 3, 4, 5, 7} : Finset ℕ))
    (hn : n ∈ ({1, 2, 3, 4, 5, 7} : Finset ℕ)) (v : ℤ × ℤ × ℤ) :
    sampleCollisions table3SampleRadicands l m n v =
      (table3SampleRadicands.filter
        (fun d ↦ (table3Coeff d l, table3Coeff d m, table3Coeff d n) = v)).card := by
  rw [sampleCollisions_def]; congr 1; refine Finset.filter_congr fun d hd ↦ ?_
  rw [zetaTriple_eq_table3Coeff hd hl hm hn]

/-- On `table3SampleRadicands`, `[1, 2, 4]` produces `3` collisions at `(1, 0, 1)`. -/
theorem sampleCollisions_table3_1_2_4_one_zero_one :
    sampleCollisions table3SampleRadicands 1 2 4 (1, 0, 1) = 3 := by
  rw [sampleCollisions_table3_eq_filter (by decide) (by decide) (by decide)]; decide

/-- On `table3SampleRadicands`, `[1, 2, 4]` produces `2` collisions at `(1, 2, 3)`. -/
theorem sampleCollisions_table3_1_2_4_one_two_three :
    sampleCollisions table3SampleRadicands 1 2 4 (1, 2, 3) = 2 := by
  rw [sampleCollisions_table3_eq_filter (by decide) (by decide) (by decide)]; decide

/-- On `table3SampleRadicands`, `[2, 4, 7]` has `2` collisions at `(0, 1, 0)` (`5` and `61`). -/
theorem sampleCollisions_table3_2_4_7_zero_one_zero :
    sampleCollisions table3SampleRadicands 2 4 7 (0, 1, 0) = 2 := by
  rw [sampleCollisions_table3_eq_filter (by decide) (by decide) (by decide)]; decide

/-- On `table3SampleRadicands`, `[2, 4, 7]` has `sampleCollisions ≤ 1` at every `v ≠ (0, 1, 0)`. -/
theorem sampleCollisions_table3_2_4_7_le_one_of_ne {v : ℤ × ℤ × ℤ} (hv : v ≠ (0, 1, 0)) :
    sampleCollisions table3SampleRadicands 2 4 7 v ≤ 1 := by
  rw [sampleCollisions_table3_eq_filter (by decide) (by decide) (by decide), Finset.card_le_one]
  intro d₁ hd₁ d₂ hd₂; rw [Finset.mem_filter] at hd₁ hd₂
  have heq := hd₁.2.trans hd₂.2.symm
  have hne : (table3Coeff d₁ 2, table3Coeff d₁ 4, table3Coeff d₁ 7) ≠ (0, 1, 0) := by rwa [hd₁.2]
  have hm₁ := hd₁.1; have hm₂ := hd₂.1; revert heq hne
  fin_cases hm₁ <;> fin_cases hm₂ <;> decide

/-- On `table3SampleRadicands`, `[2, 4, 7]` produces zero cross-class collisions between
`{5, 33, 61}` and `{10, 15, 65, 1309}`. -/
theorem disjoint_table3_class1_class2_2_4_7 :
    Disjoint (({5, 33, 61} : Finset ℕ).image (fun d : ℕ ↦ zetaTriple (d : ℤ) 2 4 7))
      (({10, 15, 65, 1309} : Finset ℕ).image (fun d : ℕ ↦ zetaTriple (d : ℤ) 2 4 7)) := by
  have h1 : (({5, 33, 61} : Finset ℕ).image (fun d : ℕ ↦ zetaTriple (d : ℤ) 2 4 7)) =
      ({5, 33, 61} : Finset ℕ).image
        (fun d ↦ (table3Coeff d 2, table3Coeff d 4, table3Coeff d 7)) :=
    Finset.image_congr fun d hd ↦ zetaTriple_eq_table3Coeff
      (by revert d hd; decide) (by decide) (by decide) (by decide)
  have h2 : (({10, 15, 65, 1309} : Finset ℕ).image (fun d : ℕ ↦ zetaTriple (d : ℤ) 2 4 7)) =
      ({10, 15, 65, 1309} : Finset ℕ).image
        (fun d ↦ (table3Coeff d 2, table3Coeff d 4, table3Coeff d 7)) :=
    Finset.image_congr fun d hd ↦ zetaTriple_eq_table3Coeff
      (by revert d hd; decide) (by decide) (by decide) (by decide)
  rw [h1, h2]; decide

/-- On `table3SampleRadicands`, `[2, 3, 7]` has `sampleCollisions ≤ 1` at every vector `v`. -/
theorem sampleCollisions_table3_2_3_7_le_one (v : ℤ × ℤ × ℤ) :
    sampleCollisions table3SampleRadicands 2 3 7 v ≤ 1 := by
  rw [sampleCollisions_table3_eq_filter (by decide) (by decide) (by decide), Finset.card_le_one]
  intro d₁ hd₁ d₂ hd₂; rw [Finset.mem_filter] at hd₁ hd₂
  have heq := hd₁.2.trans hd₂.2.symm; have hm₁ := hd₁.1; have hm₂ := hd₂.1; revert heq
  fin_cases hm₁ <;> fin_cases hm₂ <;> decide

/-! ### Example 3.11 & Section 3.5 Table 6 (`\label{ex665740985}`, `\label{tab:best13}`) -/

/-- Whenever `(g_1, g_{1,2}, g_2) = (18, 18, 57)`, there are no pure class-`1` bubbles relative to
class `2`. -/
theorem pureBubbles_eq_empty_of_example_665_740_985 {X : ℝ} {l m n : ℕ}
    (hg1 : countingG X 1 l m n = 18) (hg12 : countingGInter X 1 2 l m n = 18) :
    pureBubbles X 1 2 l m n = ∅ :=
  (pureBubbles_eq_empty_iff X 1 2 l m n).mpr (hg1.trans hg12.symm)

/-- Whenever `(g_1, g_{1,2}, g_2) = (18, 18, 57)`, the number of pure class-`2` bubbles relative to
class `1` is `39`. -/
theorem card_pureBubbles_two_one_of_example_665_740_985 {X : ℝ} {l m n : ℕ}
    (hg12 : countingGInter X 1 2 l m n = 18) (hg2 : countingG X 2 l m n = 57) :
    (pureBubbles X 2 1 l m n).card = 39 := by
  rw [card_pureBubbles, countingGInter_comm, hg2, hg12]

/-- Whenever `(g_1, g_{1,2}, g_2) = (18, 18, 57)`, `C_{1,2}(l, m, n) = 6 / 13`, within `10⁻⁶` of
`0.461538`. -/
theorem separabilityCost_of_example_665_740_985 {X : ℝ} {l m n : ℕ}
    (hg1 : countingG X 1 l m n = 18) (hg12 : countingGInter X 1 2 l m n = 18)
    (hg2 : countingG X 2 l m n = 57) :
    separabilityCost X 1 2 l m n = 6 / 13 ∧
      |separabilityCost X 1 2 l m n - 0.461538| < (10 : ℝ)⁻¹ * ((10 : ℝ) ^ 5)⁻¹ := by
  have hcost : separabilityCost X 1 2 l m n = 6 / 13 := by
    rw [separabilityCost_def, hg1, hg12, hg2]; norm_num
  exact ⟨hcost, by rw [hcost]; norm_num⟩

/-- The `15` cost-minimizing rows `((l, m, n), (g_1, g_{1,3}, g_3))` for `{1, 3}`. -/
@[expose] def table6Best13Rows : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
  [((62, 904, 1120), (14, 10, 12)), ((65, 1166, 1868), (18, 15, 21)),
   ((65, 1300, 1604), (19, 15, 20)), ((65, 1316, 1820), (18, 15, 21)),
   ((258, 1456, 1784), (19, 15, 20)), ((258, 1580, 1784), (17, 15, 22)),
   ((262, 1324, 1616), (12, 10, 14)), ((262, 1280, 1844), (14, 10, 12)),
   ((269, 1436, 1844), (21, 15, 18)), ((274, 1316, 1820), (12, 10, 14)),
   ((274, 1324, 1576), (12, 10, 14)), ((289, 1436, 1576), (19, 15, 20)),
   ((1364, 1568, 1913), (26, 20, 26)), ((1374, 1444, 1664), (20, 15, 19)),
   ((1468, 1802, 1984), (20, 15, 19))]

/-- Every row of `table6Best13Rows` has cost ratio `5 / 3` and is not a triple of primes. -/
theorem cost_eq_five_thirds_of_mem_table6Best13Rows {row : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)}
    (hrow : row ∈ table6Best13Rows) :
    (row.2.2.1 : ℝ) / ((row.2.1 : ℝ) + (row.2.2.2 : ℝ) - 2 * (row.2.2.1 : ℝ)) = 5 / 3 ∧
      ¬ (row.1.1.Prime ∧ row.1.2.1.Prime ∧ row.1.2.2.Prime) := by
  simp only [table6Best13Rows, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;>
    constructor <;> norm_num

/-- Whenever `(g_1, g_{1,3}, g_3)` matches a row of `table6Best13Rows`, `separabilityCost = 5 / 3`,
exceeding the `{1, 2}` cost `6 / 13`. -/
theorem separabilityCost_eq_five_thirds_of_mem_table6Best13Rows {X : ℝ}
    {row : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)} (hrow : row ∈ table6Best13Rows)
    (hg1 : countingG X 1 row.1.1 row.1.2.1 row.1.2.2 = row.2.1)
    (hg13 : countingGInter X 1 3 row.1.1 row.1.2.1 row.1.2.2 = row.2.2.1)
    (hg3 : countingG X 3 row.1.1 row.1.2.1 row.1.2.2 = row.2.2.2) :
    separabilityCost X 1 3 row.1.1 row.1.2.1 row.1.2.2 = 5 / 3 ∧ (6 / 13 : ℝ) < 5 / 3 := by
  rw [separabilityCost_def, hg1, hg13, hg3]
  exact ⟨(cost_eq_five_thirds_of_mem_table6Best13Rows hrow).1, by norm_num⟩

end Papers.arxiv_2209_09283
