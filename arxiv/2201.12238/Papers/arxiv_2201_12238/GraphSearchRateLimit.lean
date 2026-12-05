module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Wang, Ziyang Lu, Zhaojun Lan, Gennian
   Ge, Yiwei Zhang, "Coding schemes for locally balanced constraints", arXiv:2201.12238 (v1),
   https://arxiv.org/abs/2201.12238. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.LocallyBalanced
public import Papers.arxiv_2201_12238.OutCorePeeling

import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rate Horizon Analysis and Unbounded Counterexample for Graph-Search Coding

This module formalizes the bounded-horizon rate optimality theorem and the unbounded rate-limit
analysis for `(4, 1)`-locally balanced graph-search coding from Section IV of Wang, Lu, Lan, Ge,
and Zhang (`arXiv:2201.12238v1`) under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2201_12238.exists_max_rate_le_cutoff`:
  over any finite search horizon `ℓ - 1 ≤ m ≤ M`, the graph-search out-core code rate
  `algorithm1OutDegExp ℓ δ m / m` attains its maximum.
- `Papers.arxiv_2201_12238.tribonacci`, `Papers.arxiv_2201_12238.tribonacci_add_four`,
  `Papers.arxiv_2201_12238.exists_tribonacciRoot`,
  `Papers.arxiv_2201_12238.tribonacciRoot`:
  exact `(4, 1)`-locally balanced word count satisfying the order-$4$ shifted Tribonacci
  recurrence and the unique root `λ ∈ (1, 2)` of `X ^ 3 - X ^ 2 - X - 1`.
- `Papers.arxiv_2201_12238.tendsto_graphSearchRate_four_one`,
  `Papers.arxiv_2201_12238.not_exists_max_rate_four_one`:
  convergence of `algorithm1OutDegExp 4 1 m / m` to `log₂ λ` as `m → ∞` and proof that no
  block length `m' ≥ 3` attains the supremum rate over all `m ≥ 3`.

## Source correspondence

Corresponds to the rate-maximization step in Construction  (lines
280–287) of `Coding-for-locally-balanced-ISIT.tex`.

## Formalization Notes

In Construction , the source compares the out-core rates `s(m) / m`
across all `m ≥ ℓ - 1` and selects a largest rate `s' / m'` without specifying an upper horizon
on `m`. Over any bounded horizon `ℓ - 1 ≤ m ≤ M`, a maximizing block length exists
(`exists_max_rate_le_cutoff`). However, over unbounded `m ≥ 3` for `(ℓ, δ) = (4, 1)`, the rate
`s(m) / m` approaches `log₂ λ` (`tendsto_graphSearchRate_four_one`) while remaining strictly
below `log₂ λ` at every `m ≥ 3` because `2^s ≠ λ^m`, so no global maximum exists
(`not_exists_max_rate_four_one`).
-/

@[expose] public section

namespace Papers.arxiv_2201_12238

section RateHorizonAndCounterexample

/-- Over any bounded search horizon `ℓ - 1 ≤ m ≤ M`, the graph-search out-core code rate
`algorithm1OutDegExp ℓ δ m / m` attains its maximum. -/
theorem exists_max_rate_le_cutoff (ℓ δ M : ℕ) (hM : ℓ - 1 ≤ M) :
    ∃ m' : ℕ, ℓ - 1 ≤ m' ∧ m' ≤ M ∧
      ∀ m : ℕ, ℓ - 1 ≤ m → m ≤ M →
        (algorithm1OutDegExp ℓ δ m : ℝ) / (m : ℝ) ≤
          (algorithm1OutDegExp ℓ δ m' : ℝ) / (m' : ℝ) := by
  obtain ⟨m', hm', hmax⟩ := Finset.exists_max_image (Finset.Icc (ℓ - 1) M)
    (fun m ↦ (algorithm1OutDegExp ℓ δ m : ℝ) / (m : ℝ)) (Finset.nonempty_Icc.mpr hM)
  rw [Finset.mem_Icc] at hm'
  exact ⟨m', hm'.1, hm'.2, fun m hm1 hm2 ↦ hmax m (Finset.mem_Icc.mpr ⟨hm1, hm2⟩)⟩

private lemma hammingNorm_four_bounds {w : Fin 4 → ZMod 2} (hne : ∃ a b : Fin 4, w a ≠ w b) :
    1 ≤ hammingNorm w ∧ hammingNorm w ≤ 3 := by
  rcases hne with ⟨a, b, hab⟩
  have h1 : ∃ i : Fin 4, w i = 1 := by
    rcases Coding.zmod_two_eq_zero_or_one (w a) with ha | ha <;>
      rcases Coding.zmod_two_eq_zero_or_one (w b) with hb | hb
    · exact False.elim (hab (ha.trans hb.symm))
    · exact ⟨b, hb⟩
    · exact ⟨a, ha⟩
    · exact ⟨a, ha⟩
  have h0 : ∃ j : Fin 4, w j = 0 := by
    rcases Coding.zmod_two_eq_zero_or_one (w a) with ha | ha <;>
      rcases Coding.zmod_two_eq_zero_or_one (w b) with hb | hb
    · exact ⟨a, ha⟩
    · exact ⟨a, ha⟩
    · exact ⟨b, hb⟩
    · exact False.elim (hab (ha.trans hb.symm))
  rcases h1 with ⟨i1, hi1⟩
  rcases h0 with ⟨i0, hi0⟩
  rw [hammingNorm]
  refine ⟨Finset.card_pos.mpr ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi1]⟩⟩, ?_⟩
  have hsub : (Finset.univ.filter fun i : Fin 4 ↦ w i ≠ 0) ⊆ Finset.univ.erase i0 := by
    intro i hi
    rw [Finset.mem_filter] at hi
    exact Finset.mem_erase.mpr ⟨fun heq ↦ hi.2 (heq ▸ hi0), Finset.mem_univ _⟩
  have hcard : (Finset.univ.erase i0 : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)

/-- Tribonacci word count `tribonacci n = (Coding.locallyBalancedWords n 4 1).card`. -/
def tribonacci (n : ℕ) : ℕ :=
  (Coding.locallyBalancedWords n 4 1).card

/-- Definitional unfolding of `tribonacci`. -/
lemma tribonacci_def (n : ℕ) : tribonacci n = (Coding.locallyBalancedWords n 4 1).card :=
  rfl

private lemma tribonacci_zero : tribonacci 0 = 1 := by decide
private lemma tribonacci_one : tribonacci 1 = 2 := by decide
private lemma tribonacci_two : tribonacci 2 = 4 := by decide
private lemma tribonacci_three : tribonacci 3 = 8 := by decide

private lemma zmod2_one_sub_ne (b : ZMod 2) : 1 - b ≠ b := by
  rcases Coding.zmod_two_eq_zero_or_one b with rfl | rfl <;> decide

private lemma zmod2_eq_one_sub_of_ne {a b : ZMod 2} (h : a ≠ b) : a = 1 - b := by
  rcases Coding.zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases Coding.zmod_two_eq_zero_or_one b with rfl | rfl <;>
    simp_all

private lemma isLocallyBalanced_cons_complement {n : ℕ} (hn : 1 ≤ n)
    {v : Fin n → ZMod 2} (hv : Coding.IsLocallyBalanced 4 1 v) :
    Coding.IsLocallyBalanced 4 1 (Fin.cons (1 - v ⟨0, hn⟩) v) := by
  rw [Coding.isLocallyBalanced_iff_two_mul_int] at hv ⊢
  intro i hi
  cases i with
  | zero =>
      have hne : Coding.wordSlice (Fin.cons (1 - v ⟨0, hn⟩) v) 0 4 hi ⟨0, by decide⟩ ≠
          Coding.wordSlice (Fin.cons (1 - v ⟨0, hn⟩) v) 0 4 hi ⟨1, by decide⟩ := by
        change 1 - v ⟨0, hn⟩ ≠ v ⟨0, hn⟩
        exact zmod2_one_sub_ne (v ⟨0, hn⟩)
      have hb := hammingNorm_four_bounds ⟨⟨0, by decide⟩, ⟨1, by decide⟩, hne⟩
      omega
  | succ j =>
      have hj : j + 4 ≤ n := by omega
      have hslice : Coding.wordSlice (Fin.cons (1 - v ⟨0, hn⟩) v) (j + 1) 4 hi =
          Coding.wordSlice v j 4 hj := by
        ext r
        rw [Coding.wordSlice_apply, Coding.wordSlice_apply]
        have hidx : (⟨j + 1 + r.1, by omega⟩ : Fin (n + 1)) =
            Fin.succ ⟨j + r.1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hidx, Fin.cons_succ]
      rw [hslice]
      exact hv j hj

private lemma isLocallyBalanced_cons_same {n : ℕ} (hn : 2 ≤ n)
    {v : Fin n → ZMod 2} (hv : Coding.IsLocallyBalanced 4 1 v)
    (h01 : v ⟨0, by omega⟩ ≠ v ⟨1, by omega⟩) :
    Coding.IsLocallyBalanced 4 1 (Fin.cons (v ⟨0, by omega⟩) v) := by
  rw [Coding.isLocallyBalanced_iff_two_mul_int] at hv ⊢
  intro i hi
  cases i with
  | zero =>
      have hne : Coding.wordSlice (Fin.cons (v ⟨0, by omega⟩) v) 0 4 hi ⟨1, by decide⟩ ≠
          Coding.wordSlice (Fin.cons (v ⟨0, by omega⟩) v) 0 4 hi ⟨2, by decide⟩ := by
        change v ⟨0, by omega⟩ ≠ v ⟨1, by omega⟩
        exact h01
      have hb := hammingNorm_four_bounds ⟨⟨1, by decide⟩, ⟨2, by decide⟩, hne⟩
      omega
  | succ j =>
      have hj : j + 4 ≤ n := by omega
      have hslice : Coding.wordSlice (Fin.cons (v ⟨0, by omega⟩) v) (j + 1) 4 hi =
          Coding.wordSlice v j 4 hj := by
        ext r
        rw [Coding.wordSlice_apply, Coding.wordSlice_apply]
        have hidx : (⟨j + 1 + r.1, by omega⟩ : Fin (n + 1)) =
            Fin.succ ⟨j + r.1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hidx, Fin.cons_succ]
      rw [hslice]
      exact hv j hj

/-- For all `k : ℕ`,
`tribonacci (k + 4) = tribonacci (k + 3) + tribonacci (k + 2) + tribonacci (k + 1)`. -/
theorem tribonacci_add_four (k : ℕ) :
    tribonacci (k + 4) = tribonacci (k + 3) + tribonacci (k + 2) + tribonacci (k + 1) := by
  rw [tribonacci, tribonacci, tribonacci, tribonacci]
  set S := Coding.locallyBalancedWords (k + 4) 4 1
  set S1 := S.filter fun w ↦ w ⟨0, by omega⟩ ≠ w ⟨1, by omega⟩
  set S2 := S.filter fun w ↦ w ⟨0, by omega⟩ = w ⟨1, by omega⟩ ∧ w ⟨1, by omega⟩ ≠ w ⟨2, by omega⟩
  set S3 := S.filter fun w ↦ w ⟨0, by omega⟩ = w ⟨1, by omega⟩ ∧ w ⟨1, by omega⟩ = w ⟨2, by omega⟩
  have hunion : S = S1 ∪ (S2 ∪ S3) := by
    ext w
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter]
    by_cases h01 : w ⟨0, by omega⟩ = w ⟨1, by omega⟩ <;>
      by_cases h12 : w ⟨1, by omega⟩ = w ⟨2, by omega⟩ <;>
      tauto
  have hdisj1 : Disjoint S1 (S2 ∪ S3) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw23
    rw [Finset.mem_filter] at hw1
    rcases Finset.mem_union.mp hw23 with hw2 | hw3
    · rw [Finset.mem_filter] at hw2; exact hw1.2 hw2.2.1
    · rw [Finset.mem_filter] at hw3; exact hw1.2 hw3.2.1
  have hdisj2 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro w hw2 hw3
    rw [Finset.mem_filter] at hw2 hw3
    exact hw2.2.2 hw3.2.2
  have hcard_split : S.card = S1.card + S2.card + S3.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
      add_assoc]
  have htail_lb : ∀ {n : ℕ} {w : Fin (n + 1) → ZMod 2},
      Coding.IsLocallyBalanced 4 1 w → Coding.IsLocallyBalanced 4 1 (Fin.tail w) := by
    intro n w hw i hi
    have hslice : Coding.wordSlice (Fin.tail w) i 4 hi =
        Coding.wordSlice w (i + 1) 4 (by omega) := by
      ext r
      rw [Coding.wordSlice_apply, Coding.wordSlice_apply]
      change w (Fin.succ ⟨i + r.1, by omega⟩) = w ⟨i + 1 + r.1, by omega⟩
      congr 1; ext; simp; omega
    rw [hslice]
    exact hw (i + 1) (by omega)
  have h1_eq : (Coding.locallyBalancedWords (k + 3) 4 1).card = S1.card := by
    refine Finset.card_bij (fun v _ ↦ Fin.cons (1 - v ⟨0, by omega⟩) v) ?_ ?_ ?_
    · intro v hv
      rw [Coding.mem_locallyBalancedWords] at hv
      rw [Finset.mem_filter, Coding.mem_locallyBalancedWords]
      exact ⟨isLocallyBalanced_cons_complement (by omega) hv,
        by change 1 - v ⟨0, by omega⟩ ≠ v ⟨0, by omega⟩; exact zmod2_one_sub_ne _⟩
    · intro v1 _ v2 _ heq
      ext j
      simpa using congr_fun heq j.succ
    · intro w hw
      rw [Finset.mem_filter, Coding.mem_locallyBalancedWords] at hw
      refine ⟨Fin.tail w, Coding.mem_locallyBalancedWords.mpr (htail_lb hw.1), ?_⟩
      have h0 : 1 - (Fin.tail w) ⟨0, by omega⟩ = w ⟨0, by omega⟩ :=
        (zmod2_eq_one_sub_of_ne hw.2).symm
      rw [h0]
      exact Fin.cons_self_tail w
  have h2_eq : (Coding.locallyBalancedWords (k + 2) 4 1).card = S2.card := by
    refine Finset.card_bij
      (fun v _ ↦ Fin.cons (1 - v ⟨0, by omega⟩) (Fin.cons (1 - v ⟨0, by omega⟩) v)) ?_ ?_ ?_
    · intro v hv
      rw [Coding.mem_locallyBalancedWords] at hv
      rw [Finset.mem_filter, Coding.mem_locallyBalancedWords]
      have hne0 : 1 - v ⟨0, by omega⟩ ≠ v ⟨0, by omega⟩ := zmod2_one_sub_ne _
      have hc1 := isLocallyBalanced_cons_complement (by omega) hv
      have hc2 := isLocallyBalanced_cons_same (by omega) hc1
        (by change 1 - v ⟨0, by omega⟩ ≠ v ⟨0, by omega⟩; exact hne0)
      exact ⟨hc2, rfl, hne0⟩
    · intro v1 _ v2 _ heq
      ext j
      simpa using congr_fun heq j.succ.succ
    · intro w hw
      rw [Finset.mem_filter, Coding.mem_locallyBalancedWords] at hw
      let v := Fin.tail (Fin.tail w)
      refine ⟨v, Coding.mem_locallyBalancedWords.mpr (htail_lb (htail_lb hw.1)), ?_⟩
      have h1 : 1 - v ⟨0, by omega⟩ = w ⟨1, by omega⟩ := (zmod2_eq_one_sub_of_ne hw.2.2).symm
      have h0 : 1 - v ⟨0, by omega⟩ = w ⟨0, by omega⟩ := h1.trans hw.2.1.symm
      ext i
      rcases i with ⟨_ | _ | j, hi⟩
      · exact h0
      · exact h1
      · rfl
  have h3_eq : (Coding.locallyBalancedWords (k + 1) 4 1).card = S3.card := by
    refine Finset.card_bij
      (fun u _ ↦ Fin.cons (1 - u ⟨0, by omega⟩)
        (Fin.cons (1 - u ⟨0, by omega⟩) (Fin.cons (1 - u ⟨0, by omega⟩) u))) ?_ ?_ ?_
    · intro u hu
      rw [Coding.mem_locallyBalancedWords] at hu
      rw [Finset.mem_filter, Coding.mem_locallyBalancedWords]
      have hne0 : 1 - u ⟨0, by omega⟩ ≠ u ⟨0, by omega⟩ := zmod2_one_sub_ne _
      have hc1 := isLocallyBalanced_cons_complement (by omega) hu
      have hc2 := isLocallyBalanced_cons_same (by omega) hc1
        (by change 1 - u ⟨0, by omega⟩ ≠ u ⟨0, by omega⟩; exact hne0)
      have hc3 : Coding.IsLocallyBalanced 4 1
          (Fin.cons (1 - u ⟨0, by omega⟩)
            (Fin.cons (1 - u ⟨0, by omega⟩) (Fin.cons (1 - u ⟨0, by omega⟩) u))) := by
        rw [Coding.isLocallyBalanced_iff_two_mul_int] at hc2 ⊢
        intro i hi
        cases i with
        | zero =>
            have hne : Coding.wordSlice
                (Fin.cons (1 - u ⟨0, by omega⟩)
                  (Fin.cons (1 - u ⟨0, by omega⟩) (Fin.cons (1 - u ⟨0, by omega⟩) u)))
                0 4 hi ⟨2, by decide⟩ ≠
                Coding.wordSlice
                (Fin.cons (1 - u ⟨0, by omega⟩)
                  (Fin.cons (1 - u ⟨0, by omega⟩) (Fin.cons (1 - u ⟨0, by omega⟩) u)))
                0 4 hi ⟨3, by decide⟩ := by
              change 1 - u ⟨0, by omega⟩ ≠ u ⟨0, by omega⟩
              exact hne0
            have hb := hammingNorm_four_bounds ⟨⟨2, by decide⟩, ⟨3, by decide⟩, hne⟩
            omega
        | succ j =>
            have hj : j + 4 ≤ k + 3 := by omega
            have hslice : Coding.wordSlice
                (Fin.cons (1 - u ⟨0, by omega⟩)
                  (Fin.cons (1 - u ⟨0, by omega⟩) (Fin.cons (1 - u ⟨0, by omega⟩) u)))
                (j + 1) 4 hi =
                Coding.wordSlice
                (Fin.cons (1 - u ⟨0, by omega⟩) (Fin.cons (1 - u ⟨0, by omega⟩) u)) j 4 hj := by
              ext r
              rw [Coding.wordSlice_apply, Coding.wordSlice_apply]
              have hidx : (⟨j + 1 + r.1, by omega⟩ : Fin (k + 4)) =
                  Fin.succ ⟨j + r.1, by omega⟩ := Fin.ext (by simp; omega)
              rw [hidx, Fin.cons_succ]
            rw [hslice]
            exact hc2 j hj
      exact ⟨hc3, rfl, rfl⟩
    · intro u1 _ u2 _ heq
      ext j
      simpa using congr_fun heq j.succ.succ.succ
    · intro w hw
      rw [Finset.mem_filter, Coding.mem_locallyBalancedWords] at hw
      have hw23 : w ⟨2, by omega⟩ ≠ w ⟨3, by omega⟩ := by
        intro heq
        have hw0 := ((Coding.isLocallyBalanced_iff_two_mul_int 4 1 w).mp hw.1) 0 (by omega)
        have hconst : ∀ r : Fin 4, Coding.wordSlice w 0 4 (by omega) r = w ⟨0, by omega⟩ := by
          intro r
          fin_cases r
          · rfl
          · exact hw.2.1.symm
          · exact hw.2.2.symm.trans hw.2.1.symm
          · exact heq.symm.trans (hw.2.2.symm.trans hw.2.1.symm)
        rcases Coding.zmod_two_eq_zero_or_one (w ⟨0, by omega⟩) with hb | hb
        · have h0 : hammingNorm (Coding.wordSlice w 0 4 (by omega)) = 0 := by
            rw [hammingNorm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro r _; rw [hconst r, hb]; decide
          omega
        · have h4 : hammingNorm (Coding.wordSlice w 0 4 (by omega)) = 4 := by
            rw [hammingNorm]
            have hf : (Finset.univ.filter fun r : Fin 4 ↦
                Coding.wordSlice w 0 4 (by omega) r ≠ 0) = Finset.univ := by
              ext r
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              rw [hconst r, hb]; decide
            rw [hf, Finset.card_fin]
          omega
      let u := Fin.tail (Fin.tail (Fin.tail w))
      refine ⟨u, Coding.mem_locallyBalancedWords.mpr (htail_lb (htail_lb (htail_lb hw.1))), ?_⟩
      have h2 : 1 - u ⟨0, by omega⟩ = w ⟨2, by omega⟩ := (zmod2_eq_one_sub_of_ne hw23).symm
      have h1 : 1 - u ⟨0, by omega⟩ = w ⟨1, by omega⟩ := h2.trans hw.2.2.symm
      have h0 : 1 - u ⟨0, by omega⟩ = w ⟨0, by omega⟩ := h1.trans hw.2.1.symm
      ext i
      rcases i with ⟨_ | _ | _ | j, hi⟩
      · exact h0
      · exact h1
      · exact h2
      · rfl
  omega

/-- Existence of a real root `λ ∈ (1, 2)` of the Tribonacci polynomial `X ^ 3 - X ^ 2 - X - 1`. -/
lemma exists_tribonacciRoot :
    ∃ r : ℝ, 1 < r ∧ r < 2 ∧ r ^ 3 - r ^ 2 - r - 1 = 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - x ^ 2 - x - 1
  have hf : Continuous f := by fun_prop
  have hiv : (0 : ℝ) ∈ Set.Ioo (f 1) (f 2) := ⟨by norm_num [f], by norm_num [f]⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2)
    hf.continuousOn hiv
  exact ⟨r, hr_mem.1, hr_mem.2, hr_eq⟩

/-- Unique real root `λ ∈ (1, 2)` of the Tribonacci polynomial `X ^ 3 - X ^ 2 - X - 1`. -/
noncomputable def tribonacciRoot : ℝ :=
  Classical.choose exists_tribonacciRoot

private lemma one_lt_tribonacciRoot : 1 < tribonacciRoot :=
  (Classical.choose_spec exists_tribonacciRoot).1

private lemma tribonacciRoot_lt_two : tribonacciRoot < 2 :=
  (Classical.choose_spec exists_tribonacciRoot).2.1

private lemma tribonacciRoot_poly_zero :
    tribonacciRoot ^ 3 - tribonacciRoot ^ 2 - tribonacciRoot - 1 = 0 :=
  (Classical.choose_spec exists_tribonacciRoot).2.2

private lemma two_pow_ne_tribonacciRoot_pow (m s : ℕ) (hm : 1 ≤ m) :
    (2 : ℝ) ^ s ≠ tribonacciRoot ^ m := by
  intro heq
  have h1 : 1 < tribonacciRoot := one_lt_tribonacciRoot
  have hs : 1 ≤ s := by
    by_contra hs0
    have hs_eq : s = 0 := by omega
    subst hs_eq
    have hgt : 1 < tribonacciRoot ^ m := one_lt_pow₀ h1 (by omega)
    linarith
  let P : Polynomial ℤ := Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X - 1
  have hP_sub : P = Polynomial.X ^ 3 - (Polynomial.X ^ 2 + Polynomial.X + 1) := by
    dsimp [P]; ring
  have hdeg_tail :
      (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ).natDegree <
        (Polynomial.X ^ 3 : Polynomial ℤ).natDegree := by
    have h12 : (Polynomial.X ^ 2 + Polynomial.X : Polynomial ℤ).natDegree ≤ 2 :=
      le_trans (Polynomial.natDegree_add_le _ _) (by simp)
    have h123 : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ).natDegree ≤ 2 :=
      le_trans (Polynomial.natDegree_add_le _ _) (by simpa using h12)
    simp only [Polynomial.natDegree_X_pow]
    omega
  have hdeg_lt : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ).degree < (3 : ℕ) :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (by simpa [Polynomial.natDegree_X_pow] using hdeg_tail))
  have hP_monic : P.Monic := by
    rw [hP_sub]
    exact Polynomial.monic_X_pow_sub hdeg_lt
  have hP_deg : P.natDegree = 3 := by
    rw [hP_sub, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg_tail,
      Polynomial.natDegree_X_pow]
  let Pq : Polynomial ℚ := P.map (Int.castRingHom ℚ)
  have hPq_monic : Pq.Monic := hP_monic.map _
  have hPq_deg : Pq.natDegree = 3 := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hP_deg]
  have hPq_no_root : ∀ r : ℚ, ¬ Pq.IsRoot r := by
    intro r hr
    rw [Polynomial.IsRoot] at hr
    have hr_eq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    have heval_num : Pq.eval ((r.num : ℚ) / (r.den : ℚ)) = 0 := by rwa [← hr_eq]
    have hmul : (((r.num : ℚ) / (r.den : ℚ)) ^ 3 - ((r.num : ℚ) / (r.den : ℚ)) ^ 2 -
        ((r.num : ℚ) / (r.den : ℚ)) - 1) * (r.den : ℚ) ^ 3 = 0 := by
      have hval : Pq.eval ((r.num : ℚ) / (r.den : ℚ)) =
          ((r.num : ℚ) / (r.den : ℚ)) ^ 3 - ((r.num : ℚ) / (r.den : ℚ)) ^ 2 -
            ((r.num : ℚ) / (r.den : ℚ)) - 1 := by
        simp only [Pq, P, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_one, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one]
      rw [← hval, heval_num, zero_mul]
    have hz_eq : r.num ^ 3 - r.num ^ 2 * (r.den : ℤ) -
        r.num * (r.den : ℤ) ^ 2 - (r.den : ℤ) ^ 3 = 0 := by
      have hq : ((r.num ^ 3 - r.num ^ 2 * (r.den : ℤ) -
          r.num * (r.den : ℤ) ^ 2 - (r.den : ℤ) ^ 3 : ℤ) : ℚ) = 0 := by
        push_cast
        field_simp [hden_ne] at hmul
        linarith
      exact_mod_cast hq
    have hdvd_num : (r.den : ℤ) ∣ r.num ^ 3 :=
      ⟨r.num ^ 2 + r.num * (r.den : ℤ) + (r.den : ℤ) ^ 2, by linarith⟩
    have hcop : IsCoprime (r.den : ℤ) (r.num ^ 3) :=
      ((Int.isCoprime_iff_nat_coprime.mpr r.reduced).symm).pow_right
    have hdvd1 : (r.den : ℤ) ∣ 1 := by
      rcases hcop with ⟨a, b, hab⟩
      rcases hdvd_num with ⟨c, hc⟩
      exact ⟨a + b * c, by rw [hc] at hab; linear_combination hab.symm⟩
    have hden_unit : IsUnit (r.den : ℤ) := isUnit_of_dvd_one hdvd1
    have hden1 : (r.den : ℤ) = 1 := by
      rcases Int.isUnit_iff.mp hden_unit with h | h <;> omega
    rw [hden1] at hz_eq
    have hnum_unit : IsUnit r.num :=
      isUnit_of_dvd_one ⟨r.num ^ 2 - r.num - 1, by linarith⟩
    rcases Int.isUnit_iff.mp hnum_unit with h | h
    · rw [h] at hz_eq; norm_num at hz_eq
    · rw [h] at hz_eq; norm_num at hz_eq
  have hPq_irred : Irreducible Pq := by
    refine ⟨fun hu ↦ ?_, fun A B hAB ↦ ?_⟩
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    · by_contra hnot
      rw [not_or] at hnot
      have hA0 : A ≠ 0 := fun h ↦ by rw [h, zero_mul] at hAB; exact hPq_monic.ne_zero hAB
      have hB0 : B ≠ 0 := fun h ↦ by rw [h, mul_zero] at hAB; exact hPq_monic.ne_zero hAB
      have hdegA : 1 ≤ A.natDegree := by
        by_contra h0
        have ha0 : A.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha0] at hnot hA0
        exact hnot.1 (Polynomial.isUnit_C.mpr (Ne.isUnit (by simpa using hA0)))
      have hdegB : 1 ≤ B.natDegree := by
        by_contra h0
        have hb0 : B.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0] at hnot hB0
        exact hnot.2 (Polynomial.isUnit_C.mpr (Ne.isUnit (by simpa using hB0)))
      have hmul_deg : A.natDegree + B.natDegree = 3 := by
        rw [← Polynomial.natDegree_mul hA0 hB0, ← hAB, hPq_deg]
      have hex_deg1 : ∃ Q : Polynomial ℚ, Q ∣ Pq ∧ Q.natDegree = 1 := by
        rcases (by omega : A.natDegree = 1 ∨ B.natDegree = 1) with h1 | h1
        · exact ⟨A, ⟨B, hAB⟩, h1⟩
        · exact ⟨B, ⟨A, by rw [hAB, mul_comm]⟩, h1⟩
      rcases hex_deg1 with ⟨Q, hQ_dvd, hQ_deg⟩
      have hQ_eq : Q = Polynomial.C (Q.coeff 1) * Polynomial.X + Polynomial.C (Q.coeff 0) := by
        ext n
        rcases n with _ | _ | n
        · simp
        · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
            mul_one, Polynomial.coeff_C_succ, add_zero]
        · have hlt : Q.natDegree < n + 2 := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Polynomial.coeff_add,
            Polynomial.coeff_C_mul, Polynomial.coeff_X, ite_eq_right_iff.mpr (by omega),
            mul_zero, zero_add, Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega)]
      have hlc : Q.coeff 1 ≠ 0 := by
        intro hc
        rw [hc, map_zero, zero_mul, zero_add] at hQ_eq
        have h0 : Q.natDegree = 0 := by rw [hQ_eq]; exact Polynomial.natDegree_C _
        omega
      let r : ℚ := - Q.coeff 0 / Q.coeff 1
      have hrQ : Q.IsRoot r := by
        rw [Polynomial.IsRoot, hQ_eq]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, r]
        field_simp [hlc]
        ring
      exact hPq_no_root r (hrQ.dvd hQ_dvd)
  let F : Polynomial ℤ := Polynomial.X ^ m - Polynomial.C ((2 : ℤ) ^ s)
  let Fq : Polynomial ℚ := F.map (Int.castRingHom ℚ)
  have hPq_dvd_Fq : Pq ∣ Fq := by
    let g := EuclideanDomain.gcd Pq Fq
    have hgP : g ∣ Pq := EuclideanDomain.gcd_dvd_left Pq Fq
    have hgF : g ∣ Fq := EuclideanDomain.gcd_dvd_right Pq Fq
    rcases hgP with ⟨u, hu⟩
    rcases hPq_irred.isUnit_or_isUnit hu with hgu | huu
    · rcases hgu with ⟨v, hv⟩
      have hbez := EuclideanDomain.gcd_eq_gcd_ab Pq Fq
      have haevP : Polynomial.aeval tribonacciRoot Pq = 0 := by
        have hPq_exp : Pq = Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X - 1 := by
          simp only [Pq, P, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_one]
        rw [hPq_exp, map_sub, map_sub, map_sub, map_pow, map_pow, Polynomial.aeval_X, map_one]
        exact tribonacciRoot_poly_zero
      have haevF : Polynomial.aeval tribonacciRoot Fq = 0 := by
        have hFq_exp : Fq = Polynomial.X ^ m - Polynomial.C ((2 : ℚ) ^ s) := by
          dsimp only [Fq, F]
          rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
          simp
        rw [hFq_exp, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        have hc : algebraMap ℚ ℝ ((2 : ℚ) ^ s) = (2 : ℝ) ^ s := by simp
        rw [hc]
        linarith
      have haevg : Polynomial.aeval tribonacciRoot g = 0 := by
        change Polynomial.aeval tribonacciRoot (EuclideanDomain.gcd Pq Fq) = 0
        rw [hbez, map_add, map_mul, map_mul, haevP, haevF, zero_mul, zero_mul, add_zero]
      have haev_unit : IsUnit (Polynomial.aeval tribonacciRoot (v : Polynomial ℚ)) :=
        v.isUnit.map (Polynomial.aeval tribonacciRoot).toMonoidHom
      rw [hv, haevg] at haev_unit
      exact False.elim (not_isUnit_zero haev_unit)
    · rcases huu with ⟨v, hv⟩
      exact dvd_trans ⟨↑v⁻¹, by rw [hu, ← hv, mul_assoc, Units.mul_inv, mul_one]⟩ hgF
  have hdiv := Polynomial.modByMonic_add_div F P
  have hmod_map : (F %ₘ P).map (Int.castRingHom ℚ) = Fq %ₘ Pq := by
    dsimp only [Fq, Pq]
    exact Polynomial.map_modByMonic (p := F) (q := P) (Int.castRingHom ℚ) hP_monic
  rw [(Polynomial.modByMonic_eq_zero_iff_dvd hPq_monic).mpr hPq_dvd_Fq] at hmod_map
  have hmod0 : F %ₘ P = 0 :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hmod_map)
  rw [hmod0, zero_add] at hdiv
  have heval := congr_arg (Polynomial.eval 1) hdiv
  simp only [Polynomial.eval_mul, P, F, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, one_pow] at heval
  obtain ⟨k, hk⟩ := dvd_pow_self (2 : ℤ) (by omega : s ≠ 0)
  rw [hk] at heval
  omega

private lemma tribonacci_le_eight_mul_pow :
    ∀ n : ℕ, (tribonacci n : ℝ) ≤ 8 * tribonacciRoot ^ n := by
  have h1 : 1 < tribonacciRoot := one_lt_tribonacciRoot
  have h2 : tribonacciRoot < 2 := tribonacciRoot_lt_two
  have hcub : tribonacciRoot ^ 3 = tribonacciRoot ^ 2 + tribonacciRoot + 1 := by
    linarith [tribonacciRoot_poly_zero]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | _ | _ | _ | k
      · norm_num [tribonacci_zero]
      · rw [tribonacci_one]; norm_num; linarith
      · rw [tribonacci_two]
        have hsq : 1 ≤ tribonacciRoot ^ 2 := one_le_pow₀ h1.le
        norm_num
        linarith
      · rw [tribonacci_three]
        have hcu : 1 ≤ tribonacciRoot ^ 3 := one_le_pow₀ h1.le
        norm_num
        linarith
      · rw [tribonacci_add_four k]
        push_cast
        have h3 := ih (k + 3) (by omega)
        have h2' := ih (k + 2) (by omega)
        have h1' := ih (k + 1) (by omega)
        have hpow : tribonacciRoot ^ (k + 4) =
            tribonacciRoot ^ (k + 3) + tribonacciRoot ^ (k + 2) + tribonacciRoot ^ (k + 1) := by
          calc tribonacciRoot ^ (k + 4)
              = tribonacciRoot ^ (k + 1) * tribonacciRoot ^ 3 := by ring
            _ = tribonacciRoot ^ (k + 1) * (tribonacciRoot ^ 2 + tribonacciRoot + 1) := by
                rw [hcub]
            _ = tribonacciRoot ^ (k + 3) + tribonacciRoot ^ (k + 2) +
                  tribonacciRoot ^ (k + 1) := by ring
        linarith

private lemma graphSearchRate_four_one_lt_logb (m : ℕ) (hm : 3 ≤ m) :
    (algorithm1OutDegExp 4 1 m : ℝ) / (m : ℝ) < Real.logb 2 tribonacciRoot := by
  set s := algorithm1OutDegExp 4 1 m
  have h4 : Even 4 := by decide
  have h1 : 0 < 1 := by decide
  have hle_pow : (2 : ℝ) ^ s ≤ tribonacciRoot ^ m := by
    by_contra hlt
    rw [not_le] at hlt
    have hlam_pos : 0 < tribonacciRoot ^ m := pow_pos (by linarith [one_lt_tribonacciRoot]) m
    have hratio : 1 < (2 : ℝ) ^ s / tribonacciRoot ^ m := (one_lt_div hlam_pos).mpr hlt
    have htend := tendsto_pow_atTop_atTop_of_one_lt hratio
    obtain ⟨k, hk8, hk1⟩ :=
      (htend.eventually (Filter.eventually_gt_atTop 8)).and
        (Filter.eventually_ge_atTop 1) |>.exists
    have hinj := graphSearchEncode_injective 4 1 m h4 h1 k
    have hcard_le : 2 ^ (k * s) ≤ tribonacci (k * m) := by
      have hdom : (Finset.univ : Finset (Fin (k * s) → ZMod 2)).card = 2 ^ (k * s) := by simp
      rw [← hdom, tribonacci]
      refine Finset.card_le_card_of_injOn (graphSearchEncode 4 1 m h4 h1 k)
        (fun x _ ↦ graphSearchEncode_mem_locallyBalancedWords 4 1 m h4 h1 (by omega) k hk1 x)
        (fun x _ y _ hxy ↦ hinj hxy)
    have htri := tribonacci_le_eight_mul_pow (k * m)
    have hpow_le : ((2 : ℝ) ^ s) ^ k ≤ 8 * (tribonacciRoot ^ m) ^ k := by
      have hcast : (((2 ^ (k * s) : ℕ) : ℝ)) ≤ (tribonacci (k * m) : ℝ) := by
        exact_mod_cast hcard_le
      have h2eq : (((2 ^ (k * s) : ℕ) : ℝ)) = ((2 : ℝ) ^ s) ^ k := by
        push_cast; rw [mul_comm k s, pow_mul]
      have hleq : tribonacciRoot ^ (k * m) = (tribonacciRoot ^ m) ^ k := by
        rw [mul_comm k m, pow_mul]
      linarith
    have hdiv_le : ((2 : ℝ) ^ s / tribonacciRoot ^ m) ^ k ≤ 8 := by
      rw [div_pow, div_le_iff₀ (pow_pos hlam_pos k)]
      exact hpow_le
    linarith
  have hne : (2 : ℝ) ^ s ≠ tribonacciRoot ^ m := two_pow_ne_tribonacciRoot_pow m s (by omega)
  have hlt_pow : (2 : ℝ) ^ s < tribonacciRoot ^ m := lt_of_le_of_ne hle_pow hne
  have hlog : Real.logb 2 ((2 : ℝ) ^ s) < Real.logb 2 (tribonacciRoot ^ m) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hlt_pow
  have hL : Real.logb 2 ((2 : ℝ) ^ s) = (s : ℝ) := by
    rw [Real.logb, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
  have hR : Real.logb 2 (tribonacciRoot ^ m) = (m : ℝ) * Real.logb 2 tribonacciRoot := by
    rw [Real.logb, Real.logb, Real.log_pow, mul_div_assoc]
  rw [hL, hR] at hlog
  exact (div_lt_iff₀ (by positivity : (0 : ℝ) < m)).mpr (by linarith)

private def cliqueFourOne (m : ℕ) : Finset (Fin m → ZMod 2) :=
  (Coding.locallyBalancedWords m 4 1).filter fun u ↦
    if h : 0 < m then u ⟨0, h⟩ = 0 ∧ u ⟨m - 1, by omega⟩ = 1 else False

private lemma cliqueFourOne_adj (m : ℕ) (hm : 1 ≤ m) {u v : Fin m → ZMod 2}
    (hu : u ∈ cliqueFourOne m) (hv : v ∈ cliqueFourOne m) :
    (Coding.concatLocallyBalancedDigraph 4 1 m).Adj u v := by
  have hu_cond : u ∈ Coding.locallyBalancedWords m 4 1 ∧
      (if h : 0 < m then u ⟨0, h⟩ = 0 ∧ u ⟨m - 1, by omega⟩ = 1 else False) :=
    Finset.mem_filter.mp hu
  have hv_cond : v ∈ Coding.locallyBalancedWords m 4 1 ∧
      (if h : 0 < m then v ⟨0, h⟩ = 0 ∧ v ⟨m - 1, by omega⟩ = 1 else False) :=
    Finset.mem_filter.mp hv
  have hm0 : 0 < m := hm
  have hu01 : u ⟨0, hm⟩ = 0 ∧ u ⟨m - 1, by omega⟩ = 1 := by
    simpa [hm0] using hu_cond.2
  have hv01 : v ⟨0, hm⟩ = 0 ∧ v ⟨m - 1, by omega⟩ = 1 := by
    simpa [hm0] using hv_cond.2
  have hu_lb := (Coding.isLocallyBalanced_iff_two_mul_int 4 1 u).mp
    (Coding.mem_locallyBalancedWords.mp hu_cond.1)
  have hv_lb := (Coding.isLocallyBalanced_iff_two_mul_int 4 1 v).mp
    (Coding.mem_locallyBalancedWords.mp hv_cond.1)
  rw [Coding.concatLocallyBalancedDigraph_adj, Coding.isLocallyBalanced_iff_two_mul_int]
  intro i hi
  by_cases hi1 : i + 4 ≤ m
  · rw [Coding.wordSlice_append_left u v i 4 hi1]
    exact hu_lb i hi1
  · by_cases hi2 : m ≤ i
    · rw [Coding.wordSlice_append_right u v i 4 hi2 hi]
      exact hv_lb (i - m) (by omega)
    · have hne : Coding.wordSlice (Fin.append u v) i 4 hi ⟨m - 1 - i, by omega⟩ ≠
          Coding.wordSlice (Fin.append u v) i 4 hi ⟨m - i, by omega⟩ := by
        simp only [Coding.wordSlice_apply]
        have hL : (⟨i + (m - 1 - i), by omega⟩ : Fin (m + m)) =
            Fin.castAdd m ⟨m - 1, by omega⟩ := by ext; simp; omega
        have hR : (⟨i + (m - i), by omega⟩ : Fin (m + m)) =
            Fin.natAdd m ⟨0, hm⟩ := by ext; simp; omega
        rw [hL, Fin.append_left, hR, Fin.append_right, hu01.2, hv01.1]
        decide
      have hb := hammingNorm_four_bounds ⟨⟨m - 1 - i, by omega⟩, ⟨m - i, by omega⟩, hne⟩
      omega

private def padWordFourOne (n : ℕ) (hn : 1 ≤ n) (w : Fin n → ZMod 2) : Fin (n + 6) → ZMod 2 :=
  fun i ↦
    if i.1 = 0 then 0
    else if i.1 = 1 then w ⟨0, hn⟩
    else if i.1 = 2 then 1 - w ⟨0, hn⟩
    else if hi3 : i.1 < n + 3 then w ⟨i.1 - 3, by omega⟩
    else if i.1 = n + 3 then 1 - w ⟨n - 1, by omega⟩
    else if i.1 = n + 4 then w ⟨n - 1, by omega⟩
    else 1

private lemma padWordFourOne_zero (n : ℕ) (hn : 1 ≤ n) (w : Fin n → ZMod 2) :
    padWordFourOne n hn w ⟨0, by omega⟩ = 0 := by
  simp [padWordFourOne]

private lemma padWordFourOne_two (n : ℕ) (hn : 1 ≤ n) (w : Fin n → ZMod 2) :
    padWordFourOne n hn w ⟨2, by omega⟩ = 1 - w ⟨0, hn⟩ := by
  simp [padWordFourOne]

private lemma padWordFourOne_mid (n : ℕ) (hn : 1 ≤ n) (w : Fin n → ZMod 2) (j : Fin n) :
    padWordFourOne n hn w ⟨3 + j.1, by omega⟩ = w j := by
  dsimp only [padWordFourOne]
  split_ifs with h0 h1 h2 h3
  · omega
  · omega
  · omega
  · congr 1; ext; simp
  · omega
  · omega
  · omega

private lemma padWordFourOne_n3 (n : ℕ) (hn : 1 ≤ n) (w : Fin n → ZMod 2) :
    padWordFourOne n hn w ⟨n + 3, by omega⟩ = 1 - w ⟨n - 1, by omega⟩ := by
  dsimp only [padWordFourOne]
  rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
    ite_eq_right_iff.mpr fun h ↦ by omega, dite_eq_right_iff.mpr fun h ↦ by omega,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]

private lemma padWordFourOne_last (n : ℕ) (hn : 1 ≤ n) (w : Fin n → ZMod 2) :
    padWordFourOne n hn w ⟨n + 5, by omega⟩ = 1 := by
  dsimp only [padWordFourOne]
  rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
    ite_eq_right_iff.mpr fun h ↦ by omega, dite_eq_right_iff.mpr fun h ↦ by omega,
    ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]

private lemma padWordFourOne_mem (n : ℕ) (hn : 1 ≤ n) {w : Fin n → ZMod 2}
    (hw : w ∈ Coding.locallyBalancedWords n 4 1) :
    padWordFourOne n hn w ∈ cliqueFourOne (n + 6) := by
  rw [Coding.mem_locallyBalancedWords, Coding.isLocallyBalanced_iff_two_mul_int] at hw
  rw [cliqueFourOne, Finset.mem_filter, Coding.mem_locallyBalancedWords,
    Coding.isLocallyBalanced_iff_two_mul_int]
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · by_cases hi2 : i ≤ 2
    · have hne : Coding.wordSlice (padWordFourOne n hn w) i 4 hi ⟨2 - i, by omega⟩ ≠
          Coding.wordSlice (padWordFourOne n hn w) i 4 hi ⟨3 - i, by omega⟩ := by
        simp only [Coding.wordSlice_apply]
        have h2 : (⟨i + (2 - i), by omega⟩ : Fin (n + 6)) = ⟨2, by omega⟩ := by ext; simp; omega
        have h3 : (⟨i + (3 - i), by omega⟩ : Fin (n + 6)) =
            ⟨3 + (⟨0, hn⟩ : Fin n).1, by omega⟩ := by
          ext; simp; omega
        rw [h2, h3, padWordFourOne_two, padWordFourOne_mid]
        exact zmod2_one_sub_ne (w ⟨0, hn⟩)
      have hb := hammingNorm_four_bounds ⟨⟨2 - i, by omega⟩, ⟨3 - i, by omega⟩, hne⟩
      omega
    · by_cases hin : i + 4 ≤ n + 3
      · have hj : (i - 3) + 4 ≤ n := by omega
        have hslice : Coding.wordSlice (padWordFourOne n hn w) i 4 hi =
            Coding.wordSlice w (i - 3) 4 hj := by
          ext r
          simp only [Coding.wordSlice_apply]
          have hidx : (⟨i + r.1, by omega⟩ : Fin (n + 6)) =
              ⟨3 + (⟨(i - 3) + r.1, by omega⟩ : Fin n).1, by omega⟩ := by ext; simp; omega
          rw [hidx, padWordFourOne_mid]
        rw [hslice]
        exact hw (i - 3) hj
      · have hne : Coding.wordSlice (padWordFourOne n hn w) i 4 hi ⟨n + 2 - i, by omega⟩ ≠
            Coding.wordSlice (padWordFourOne n hn w) i 4 hi ⟨n + 3 - i, by omega⟩ := by
          simp only [Coding.wordSlice_apply]
          have hL : (⟨i + (n + 2 - i), by omega⟩ : Fin (n + 6)) =
              ⟨3 + (⟨n - 1, by omega⟩ : Fin n).1, by omega⟩ := by ext; simp; omega
          have hR : (⟨i + (n + 3 - i), by omega⟩ : Fin (n + 6)) = ⟨n + 3, by omega⟩ := by
            ext; simp; omega
          rw [hL, hR, padWordFourOne_mid, padWordFourOne_n3]
          exact (zmod2_one_sub_ne (w ⟨n - 1, by omega⟩)).symm
        have hb := hammingNorm_four_bounds
          ⟨⟨n + 2 - i, by omega⟩, ⟨n + 3 - i, by omega⟩, hne⟩
        omega
  · split_ifs with hpos
    · refine ⟨padWordFourOne_zero n hn w, ?_⟩
      have hidx : (⟨n + 6 - 1, by omega⟩ : Fin (n + 6)) = ⟨n + 5, by omega⟩ := by ext; simp
      rw [hidx, padWordFourOne_last]
    · omega

private lemma tribonacci_sub_six_le_card_cliqueFourOne (m : ℕ) (hm : 7 ≤ m) :
    tribonacci (m - 6) ≤ (cliqueFourOne m).card := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 6 := ⟨m - 6, by omega⟩
  have hn : 1 ≤ n := by omega
  rw [Nat.add_sub_cancel, tribonacci]
  refine Finset.card_le_card_of_injOn (padWordFourOne n hn)
    (fun w hw ↦ padWordFourOne_mem n hn hw) ?_
  intro w1 _ w2 _ heq
  ext j
  have h1 := padWordFourOne_mid n hn w1 j
  have h2 := padWordFourOne_mid n hn w2 j
  rw [← h1, ← h2, heq]

private lemma tribonacciRoot_pow_le_tribonacci :
    ∀ n : ℕ, tribonacciRoot ^ n ≤ (tribonacci n : ℝ) := by
  have h1 : 1 < tribonacciRoot := one_lt_tribonacciRoot
  have h0 : 0 < tribonacciRoot := by linarith
  have h2 : tribonacciRoot < 2 := tribonacciRoot_lt_two
  have hcub : tribonacciRoot ^ 3 = tribonacciRoot ^ 2 + tribonacciRoot + 1 := by
    linarith [tribonacciRoot_poly_zero]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | _ | _ | _ | k
      · norm_num [tribonacci_zero]
      · rw [tribonacci_one]; norm_num; linarith
      · rw [tribonacci_two]
        have hsq : tribonacciRoot ^ 2 < 4 := by nlinarith
        norm_num
        linarith
      · rw [tribonacci_three]
        have hsq : tribonacciRoot ^ 2 < 4 := by nlinarith
        have hcu : tribonacciRoot ^ 3 < 8 := by nlinarith
        norm_num
        linarith
      · rw [tribonacci_add_four k]
        push_cast
        have h3 := ih (k + 3) (by omega)
        have h2' := ih (k + 2) (by omega)
        have h1' := ih (k + 1) (by omega)
        have hpow : tribonacciRoot ^ (k + 4) =
            tribonacciRoot ^ (k + 3) + tribonacciRoot ^ (k + 2) + tribonacciRoot ^ (k + 1) := by
          calc tribonacciRoot ^ (k + 4)
              = tribonacciRoot ^ (k + 1) * tribonacciRoot ^ 3 := by ring
            _ = tribonacciRoot ^ (k + 1) * (tribonacciRoot ^ 2 + tribonacciRoot + 1) := by
                rw [hcub]
            _ = tribonacciRoot ^ (k + 3) + tribonacciRoot ^ (k + 2) +
                  tribonacciRoot ^ (k + 1) := by ring
        linarith

private lemma graphSearchRate_four_one_lower (m : ℕ) (hm : 7 ≤ m) :
    Real.logb 2 tribonacciRoot - (6 * Real.logb 2 tribonacciRoot + 1) / (m : ℝ) <
      (algorithm1OutDegExp 4 1 m : ℝ) / (m : ℝ) := by
  have hlam1 : 1 < tribonacciRoot := one_lt_tribonacciRoot
  have hpow1 : 1 ≤ tribonacciRoot ^ (m - 6) := one_le_pow₀ hlam1.le
  have htri_le := tribonacci_sub_six_le_card_cliqueFourOne m hm
  have hpow_tri := tribonacciRoot_pow_le_tribonacci (m - 6)
  have hcard_pos : 1 ≤ (cliqueFourOne m).card := by
    have h1 : (1 : ℝ) ≤ ((cliqueFourOne m).card : ℝ) := by
      have hcast : (tribonacci (m - 6) : ℝ) ≤ ((cliqueFourOne m).card : ℝ) := by
        exact_mod_cast htri_le
      linarith
    exact_mod_cast h1
  let s0 := Nat.log 2 (cliqueFourOne m).card
  have hs0_le : 2 ^ s0 ≤ (cliqueFourOne m).card := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : (cliqueFourOne m).card < 2 ^ (s0 + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (cliqueFourOne m).card
  have hs0_max : s0 ≤ algorithm1OutDegExp 4 1 m := by
    have hmax := (algorithm1OutDegExp_isMax (ℓ := 4) (δ := 1) (by decide) (by decide) m).2 s0
    refine hmax ⟨cliqueFourOne m, Finset.card_pos.mp (by omega), fun u hu ↦ ?_⟩
    have hfilt : ((cliqueFourOne m).filter fun v ↦
        (Coding.concatLocallyBalancedDigraph 4 1 m).Adj u v) = cliqueFourOne m := by
      ext v
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact fun hv ↦ cliqueFourOne_adj m (by omega) hu hv
    rw [hfilt]
    exact hs0_le
  have hlt_exp : tribonacciRoot ^ (m - 6) < (2 : ℝ) ^ (algorithm1OutDegExp 4 1 m + 1) := by
    have h2pow : 2 ^ (s0 + 1) ≤ 2 ^ (algorithm1OutDegExp 4 1 m + 1) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    have hcast : ((cliqueFourOne m).card : ℝ) < (2 : ℝ) ^ (algorithm1OutDegExp 4 1 m + 1) := by
      have hnat : (cliqueFourOne m).card < 2 ^ (algorithm1OutDegExp 4 1 m + 1) :=
        lt_of_lt_of_le hlt_pow h2pow
      exact_mod_cast hnat
    have hcast2 : (tribonacci (m - 6) : ℝ) ≤ ((cliqueFourOne m).card : ℝ) := by
      exact_mod_cast htri_le
    linarith
  have hlog : Real.logb 2 (tribonacciRoot ^ (m - 6)) <
      Real.logb 2 ((2 : ℝ) ^ (algorithm1OutDegExp 4 1 m + 1)) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hlt_exp
  have hL : Real.logb 2 (tribonacciRoot ^ (m - 6)) =
      ((m - 6 : ℕ) : ℝ) * Real.logb 2 tribonacciRoot := by
    rw [Real.logb, Real.logb, Real.log_pow, mul_div_assoc]
  have hR : Real.logb 2 ((2 : ℝ) ^ (algorithm1OutDegExp 4 1 m + 1)) =
      (algorithm1OutDegExp 4 1 m : ℝ) + 1 := by
    rw [Real.logb, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
    push_cast
    rfl
  rw [hL, hR] at hlog
  have hm_cast : ((m - 6 : ℕ) : ℝ) = (m : ℝ) - 6 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [hm_cast] at hlog
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlt_mul : Real.logb 2 tribonacciRoot * (m : ℝ) - (6 * Real.logb 2 tribonacciRoot + 1) <
      (algorithm1OutDegExp 4 1 m : ℝ) := by linarith
  have hlt_div : (Real.logb 2 tribonacciRoot * (m : ℝ) - (6 * Real.logb 2 tribonacciRoot + 1)) /
      (m : ℝ) < (algorithm1OutDegExp 4 1 m : ℝ) / (m : ℝ) :=
    div_lt_div_of_pos_right hlt_mul hm_pos
  rw [sub_div, mul_div_cancel_right₀ _ hm_pos.ne'] at hlt_div
  exact hlt_div

/-- For `(ℓ, δ) = (4, 1)`, the graph-search out-core code rate `algorithm1OutDegExp 4 1 m / m`
converges to `log₂ λ` as `m → ∞`. -/
theorem tendsto_graphSearchRate_four_one :
    Filter.Tendsto (fun m : ℕ ↦ (algorithm1OutDegExp 4 1 m : ℝ) / (m : ℝ))
      Filter.atTop (nhds (Real.logb 2 tribonacciRoot)) := by
  have hinv : Filter.Tendsto (fun m : ℕ ↦ (6 * Real.logb 2 tribonacciRoot + 1) / (m : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlow_tend : Filter.Tendsto
      (fun m : ℕ ↦ Real.logb 2 tribonacciRoot - (6 * Real.logb 2 tribonacciRoot + 1) / (m : ℝ))
      Filter.atTop (nhds (Real.logb 2 tribonacciRoot)) := by
    simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨7, fun m hm ↦ (graphSearchRate_four_one_lower m hm).le⟩
  · refine Filter.eventually_atTop.mpr ⟨3, fun m hm ↦ (graphSearchRate_four_one_lt_logb m hm).le⟩

/-- Unbounded rate-maximization counterexample: for `(ℓ, δ) = (4, 1)`, no block length `m' ≥ 3`
maximizes `algorithm1OutDegExp 4 1 m / m` over all `m ≥ 3`. -/
theorem not_exists_max_rate_four_one :
    ¬ ∃ m' : ℕ, 3 ≤ m' ∧ ∀ m : ℕ, 3 ≤ m →
      (algorithm1OutDegExp 4 1 m : ℝ) / (m : ℝ) ≤
        (algorithm1OutDegExp 4 1 m' : ℝ) / (m' : ℝ) := by
  rintro ⟨m', hm', hmax⟩
  have hlt := graphSearchRate_four_one_lt_logb m' hm'
  set L := Real.logb 2 tribonacciRoot
  set r' := (algorithm1OutDegExp 4 1 m' : ℝ) / (m' : ℝ)
  have hL_pos : 0 < L := Real.logb_pos (by norm_num) one_lt_tribonacciRoot
  have heps : 0 < L - r' := sub_pos.mpr hlt
  obtain ⟨m, hm7, hm_large⟩ : ∃ m : ℕ, 7 ≤ m ∧ (6 * L + 1) / (L - r') < (m : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((6 * L + 1) / (L - r'))
    exact ⟨max 7 N, le_max_left 7 N, lt_of_lt_of_le hN (Nat.cast_le.mpr (le_max_right 7 N))⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hdiv : (6 * L + 1) / (m : ℝ) < L - r' := by
    rw [div_lt_iff₀ hm_pos]
    rw [div_lt_iff₀ heps] at hm_large
    linarith
  have hlow := graphSearchRate_four_one_lower m hm7
  have hm_le := hmax m (by omega)
  linarith

end RateHorizonAndCounterexample

end Papers.arxiv_2201_12238
