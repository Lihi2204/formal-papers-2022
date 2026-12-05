module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chugh, Supartha Podder, Swagato
   Sanyal, "Decision Tree Complexity versus Block Sensitivity and Degree", arXiv:2209.08042,
   https://arxiv.org/abs/2209.08042. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.QueryComplexity.Degree
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.LSeries.WienerIkehara.SharpCutoff

/-!
# Sensitivity, block sensitivity, and degree of symmetric Boolean functions

This module formalizes Proposition `prop:basic_facts` (9) of `arXiv:2209.08042` on non-constant
symmetric Boolean functions, including both Turán's linear sensitivity lower bound
`s(f) ≥ ⌈(n + 1) / 2⌉` and the von Zur Gathen–Roche degree lower bounds (`deg(f) ≥ p - 1` for
every prime `p ≤ n + 1`, the elementary bound `2 * deg(f) ≥ n + 1`, and the asymptotic bound
`deg(f) = n - o(n)` via the Prime Number Theorem).

It also records a compiling counterexample (`symmetricBsNeSCounterexample` on `n = 11` bits)
showing that the literal equality `bs(f) = s(f)` asserted in Proposition `prop:basic_facts` (9)
(`main.tex:927`) does not hold in general (`s(f) = 7 < 8 ≤ bs(f)`),
while the repaired inequality `bs(f) ≥ s(f) ≥ ⌈(n + 1) / 2⌉` holds for every non-constant
symmetric Boolean function and suffices for all downstream results.

## Main results

* `ceil_half_succ_le_sensitivity_of_isSymmetric`: Turán's bound `⌈(n + 1) / 2⌉ ≤ s(f)`.
* `ceil_half_succ_le_blockSensitivity_of_isSymmetric`: repaired bound `⌈(n + 1) / 2⌉ ≤ bs(f)`.
* `exists_isSymmetric_not_isConst_blockSensitivity_ne_sensitivity`: counterexample to literal
  `bs(f) = s(f)` on `11` bits.
* `succ_le_two_mul_degree_of_isSymmetric`: elementary bound `n + 1 ≤ 2 * deg(f)` for all `n`.
* `prime_sub_one_le_degree_of_isSymmetric`: von Zur Gathen–Roche prime bound `p - 1 ≤ deg(f)`
  for every prime `p ≤ n + 1`.
* `degree_symmetric_asymptotic`: `deg(f) = n - o(n)` for non-constant symmetric `f`.
-/

public section

namespace Papers.arxiv_2209_08042

open Cslib Cslib.BitString Cslib.QueryComplexity Finset Polynomial Filter

/-! ### Turán's lower bound for symmetric Boolean functions -/

/-- A function on `0, …, n` taking two distinct values must change between some consecutive pair
`k` and `k + 1`. -/
private theorem exists_step_ne {g : ℕ → Bool} {n u v : ℕ} (hu : u ≤ n) (hv : v ≤ n)
    (h : g u ≠ g v) : ∃ k, k < n ∧ g k ≠ g (k + 1) := by
  by_contra hc
  push Not at hc
  have key (k : ℕ) (hk : k ≤ n) : g k = g 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [← hc k hk, ih (by omega)]
  exact h ((key u hu).trans (key v hv).symm)

/-- **Turán's lower bound**: every non-constant symmetric Boolean function on `n` bits has
sensitivity at least `⌈(n + 1) / 2⌉ = (n + 2) / 2`. -/
theorem ceil_half_succ_le_sensitivity_of_isSymmetric {n : ℕ} {f : BooleanFunction n}
    (hf : f.IsSymmetric) (hnc : ¬ Function.IsConst f) :
    (n + 2) / 2 ≤ sensitivity f := by
  obtain ⟨g, hg⟩ := hf.exists_eq_comp_weight
  obtain ⟨x, y, hxy⟩ : ∃ x y, f x ≠ f y := by
    by_contra h
    push Not at h
    exact hnc h
  obtain ⟨k, hkn, hgk⟩ := exists_step_ne (g := g) (weight_le_length x) (weight_le_length y)
    (by rwa [hg x, hg y])
  -- At an input of weight `k`, all `n - k` false coordinates are sensitive.
  obtain ⟨u, hu⟩ := weightLayer_nonempty (n := n) hkn.le
  have huw : weight u = k := mem_weightLayer.1 hu
  have h1 : n - k ≤ sensitivity f := by
    have hcard : #{i : Fin n | u i = false} = n - k := by
      rw [card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin, huw]
    rw [← hcard]
    refine card_le_sensitivity_of_forall_isSensitiveCoord (x := u) fun i hi ↦ ?_
    have hui : u i = false := (mem_filter.1 hi).2
    change f (Function.update u i (!u i)) ≠ f u
    rw [hui, Bool.not_false, ← hg, ← hg, weight_update_true hui, huw]
    exact hgk.symm
  -- At an input of weight `k + 1`, all `k + 1` true coordinates are sensitive.
  obtain ⟨v, hv⟩ := weightLayer_nonempty (n := n) (show k + 1 ≤ n by omega)
  have hvw : weight v = k + 1 := mem_weightLayer.1 hv
  have h2 : k + 1 ≤ sensitivity f := by
    rw [← hvw, weight]
    refine card_le_sensitivity_of_forall_isSensitiveCoord (x := v) fun i hi ↦ ?_
    have hvi : v i = true := (mem_filter.1 hi).2
    change f (Function.update v i (!v i)) ≠ f v
    rw [hvi, Bool.not_true, ← hg, ← hg]
    have hw' := weight_update_false hvi
    rw [show weight (Function.update v i false) = k by omega, hvw]
    exact hgk
  omega

/-- Every non-constant symmetric Boolean function on `n` bits satisfies `n + 1 ≤ 2 * s(f)`. -/
theorem succ_le_two_mul_sensitivity_of_isSymmetric {n : ℕ} {f : BooleanFunction n}
    (hf : f.IsSymmetric) (hnc : ¬ Function.IsConst f) :
    n + 1 ≤ 2 * sensitivity f := by
  have := ceil_half_succ_le_sensitivity_of_isSymmetric hf hnc
  omega

/-- **Repaired Proposition `prop:basic_facts` (9) (block sensitivity)**: every non-constant
symmetric Boolean function on `n` bits satisfies `⌈(n + 1) / 2⌉ ≤ s(f) ≤ bs(f)`. -/
theorem ceil_half_succ_le_blockSensitivity_of_isSymmetric {n : ℕ} {f : BooleanFunction n}
    (hf : f.IsSymmetric) (hnc : ¬ Function.IsConst f) :
    (n + 2) / 2 ≤ blockSensitivity f :=
  (ceil_half_succ_le_sensitivity_of_isSymmetric hf hnc).trans (sensitivity_le_blockSensitivity f)

/-! ### Counterexample to literal `bs(f) = s(f)` in Proposition `prop:basic_facts` (9) -/

/-- A non-constant symmetric Boolean function on `11` bits that evaluates to `false` precisely on
inputs of Hamming weight `5` or `6`. Its sensitivity is `7`, while its block sensitivity is at
least `8`. -/
def symmetricBsNeSCounterexample : BooleanFunction 11 :=
  fun x ↦ decide (weight x ≠ 5 ∧ weight x ≠ 6)

/-- `symmetricBsNeSCounterexample` is symmetric. -/
theorem isSymmetric_symmetricBsNeSCounterexample :
    symmetricBsNeSCounterexample.IsSymmetric := fun _ _ h ↦ by
  simp [symmetricBsNeSCounterexample, h]

/-- `symmetricBsNeSCounterexample` is non-constant. -/
theorem not_isConst_symmetricBsNeSCounterexample :
    ¬ Function.IsConst symmetricBsNeSCounterexample := by
  intro h
  obtain ⟨x, hx⟩ := weightLayer_nonempty (n := 11) (k := 5) (by omega)
  have h5 : symmetricBsNeSCounterexample x = false := by
    simp [symmetricBsNeSCounterexample, mem_weightLayer.1 hx]
  have h0 : symmetricBsNeSCounterexample (fun _ ↦ false) = true := by
    simp [symmetricBsNeSCounterexample, weight]
  exact Bool.false_ne_true (h5.symm.trans ((h x (fun _ ↦ false)).trans h0))

/-- The sensitivity of `symmetricBsNeSCounterexample` equals `7`. -/
theorem sensitivity_symmetricBsNeSCounterexample :
    sensitivity symmetricBsNeSCounterexample = 7 := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun x _ ↦ ?_
    have hle := weight_le_length x
    have hcard_f : #{i : Fin 11 | x i = false} = 11 - weight x := by
      rw [card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin]
    by_cases h4 : weight x = 4
    · have hsub : sensitiveCoords symmetricBsNeSCounterexample x ⊆
          univ.filter (fun i : Fin 11 ↦ x i = false) := by
        intro i hi
        have hsi := mem_sensitiveCoords.1 hi
        refine mem_filter.2 ⟨mem_univ i, ?_⟩
        by_contra hne
        have hxi : x i = true := by cases h : x i <;> simp_all
        have hw' := weight_update_false hxi
        apply hsi
        simp only [symmetricBsNeSCounterexample, hxi, Bool.not_true, h4]
        have : weight (Function.update x i false) = 3 := by omega
        simp [this]
      exact (card_le_card hsub).trans (by omega)
    · by_cases h5 : weight x = 5
      · have hsub : sensitiveCoords symmetricBsNeSCounterexample x ⊆
            univ.filter (fun i : Fin 11 ↦ x i = true) := by
          intro i hi
          have hsi := mem_sensitiveCoords.1 hi
          refine mem_filter.2 ⟨mem_univ i, ?_⟩
          by_contra hne
          have hxi : x i = false := by cases h : x i <;> simp_all
          have hw' := weight_update_true hxi
          apply hsi
          simp [symmetricBsNeSCounterexample, hxi, hw', h5]
        have hwt : #{i : Fin 11 | x i = true} = 5 := h5
        exact (card_le_card hsub).trans (by omega)
      · by_cases h6 : weight x = 6
        · have hsub : sensitiveCoords symmetricBsNeSCounterexample x ⊆
              univ.filter (fun i : Fin 11 ↦ x i = false) := by
            intro i hi
            have hsi := mem_sensitiveCoords.1 hi
            refine mem_filter.2 ⟨mem_univ i, ?_⟩
            by_contra hne
            have hxi : x i = true := by cases h : x i <;> simp_all
            have hw' := weight_update_false hxi
            apply hsi
            have : weight (Function.update x i false) = 5 := by omega
            simp [symmetricBsNeSCounterexample, hxi, this, h6]
          exact (card_le_card hsub).trans (by omega)
        · by_cases h7 : weight x = 7
          · have hsub : sensitiveCoords symmetricBsNeSCounterexample x ⊆
                univ.filter (fun i : Fin 11 ↦ x i = true) := by
              intro i hi
              have hsi := mem_sensitiveCoords.1 hi
              refine mem_filter.2 ⟨mem_univ i, ?_⟩
              by_contra hne
              have hxi : x i = false := by cases h : x i <;> simp_all
              have hw' := weight_update_true hxi
              apply hsi
              simp [symmetricBsNeSCounterexample, hxi, hw', h7]
            have hwt : #{i : Fin 11 | x i = true} = 7 := h7
            exact (card_le_card hsub).trans (by omega)
          · have hempty : sensitiveCoords symmetricBsNeSCounterexample x = ∅ := by
              refine eq_empty_iff_forall_notMem.2 fun i hi ↦ ?_
              have hsi := mem_sensitiveCoords.1 hi
              apply hsi
              cases hxi : x i with
              | true =>
                have hw' := weight_update_false hxi
                simp only [symmetricBsNeSCounterexample, Bool.not_true]
                have h1 : weight (Function.update x i false) ≠ 5 := by omega
                have h2 : weight (Function.update x i false) ≠ 6 := by omega
                simp [h1, h2, h5, h6]
              | false =>
                have hw' := weight_update_true hxi
                simp only [symmetricBsNeSCounterexample, Bool.not_false, hw']
                have h1 : weight x + 1 ≠ 5 := by omega
                have h2 : weight x + 1 ≠ 6 := by omega
                simp [h1, h2, h5, h6]
            change (sensitiveCoords symmetricBsNeSCounterexample x).card ≤ 7
            rw [hempty, card_empty]
            exact Nat.zero_le 7
  · obtain ⟨x, hx⟩ := weightLayer_nonempty (n := 11) (k := 4) (by omega)
    have h4 : weight x = 4 := mem_weightLayer.1 hx
    have hcard : #{i : Fin 11 | x i = false} = 7 := by
      rw [card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin, h4]
    rw [← hcard]
    refine card_le_sensitivity_of_forall_isSensitiveCoord (x := x) fun i hi ↦ ?_
    have hxi : x i = false := (mem_filter.1 hi).2
    change symmetricBsNeSCounterexample (Function.update x i (!x i)) ≠
      symmetricBsNeSCounterexample x
    rw [hxi, Bool.not_false]
    simp [symmetricBsNeSCounterexample, weight_update_true hxi, h4]

/-- The block sensitivity of `symmetricBsNeSCounterexample` is at least `8`: at the weight-`5`
input `11111000000`, the five `1`-bits form five singleton sensitive blocks and the six `0`-bits
partition into three disjoint pairs that raise the weight to `7`. -/
theorem eight_le_blockSensitivity_symmetricBsNeSCounterexample :
    8 ≤ blockSensitivity symmetricBsNeSCounterexample := by
  let x : BitString 11 := fun i ↦ decide (i.val < 5)
  let B₀ : Block 11 := {0}
  let B₁ : Block 11 := {1}
  let B₂ : Block 11 := {2}
  let B₃ : Block 11 := {3}
  let B₄ : Block 11 := {4}
  let B₅ : Block 11 := {5, 6}
  let B₆ : Block 11 := {7, 8}
  let B₇ : Block 11 := {9, 10}
  let F : Finset (Block 11) := {B₀, B₁, B₂, B₃, B₄, B₅, B₆, B₇}
  have hcard : F.card = 8 := by decide
  have hfx : symmetricBsNeSCounterexample x = false := by decide
  have hsens : ∀ B ∈ F, IsSensitiveBlock symmetricBsNeSCounterexample x B := by
    intro B hB
    have hmem : B = B₀ ∨ B = B₁ ∨ B = B₂ ∨ B = B₃ ∨ B = B₄ ∨ B = B₅ ∨ B = B₆ ∨ B = B₇ := by
      simpa [F] using hB
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · change symmetricBsNeSCounterexample (flipBlock _ x) ≠ symmetricBsNeSCounterexample x
      rw [hfx]
      decide
  have hdisj : (F : Set (Block 11)).PairwiseDisjoint id := by
    intro A hA B hB hne
    have hAm : A = B₀ ∨ A = B₁ ∨ A = B₂ ∨ A = B₃ ∨ A = B₄ ∨ A = B₅ ∨ A = B₆ ∨ A = B₇ := by
      simpa [F] using hA
    have hBm : B = B₀ ∨ B = B₁ ∨ B = B₂ ∨ B = B₃ ∨ B = B₄ ∨ B = B₅ ∨ B = B₆ ∨ B = B₇ := by
      simpa [F] using hB
    rcases hAm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hBm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | decide
  exact hcard ▸ card_le_blockSensitivity ⟨hsens, hdisj⟩

/-- **Disproof of literal `bs(f) = s(f)` in Proposition `prop:basic_facts` (9)**: there exists a
non-constant symmetric Boolean function on `11` bits with `bs(f) ≠ s(f)` (`s(f) = 7 < 8 ≤ bs(f)`).
-/
theorem exists_isSymmetric_not_isConst_blockSensitivity_ne_sensitivity :
    ∃ f : BooleanFunction 11,
      f.IsSymmetric ∧ ¬ Function.IsConst f ∧
        sensitivity f = 7 ∧ 8 ≤ blockSensitivity f ∧ blockSensitivity f ≠ sensitivity f :=
  ⟨symmetricBsNeSCounterexample,
   isSymmetric_symmetricBsNeSCounterexample,
   not_isConst_symmetricBsNeSCounterexample,
   sensitivity_symmetricBsNeSCounterexample,
   eight_le_blockSensitivity_symmetricBsNeSCounterexample,
   by have := sensitivity_symmetricBsNeSCounterexample
      have := eight_le_blockSensitivity_symmetricBsNeSCounterexample
      omega⟩

/-! ### Degree lower bounds for symmetric Boolean functions -/

/-- A symmetric Boolean function admits a univariate real polynomial of degree at most `deg(f)`
agreeing with its weight profile on `{0, …, n}`. -/
private theorem exists_univariate_poly_of_isSymmetric {n : ℕ} {f : BooleanFunction n}
    (hf : f.IsSymmetric) :
    ∃ g : ℕ → Bool, (∀ x, g (weight x) = f x) ∧
      ∃ q : ℝ[X], q.natDegree ≤ degree f ∧
        ∀ k ≤ n, q.eval (k : ℝ) = bitVal ℝ (g k) := by
  obtain ⟨g, hg⟩ := hf.exists_eq_comp_weight
  obtain ⟨q, hqdeg, hqeval⟩ :=
    exists_natDegree_le_eval_eq_layerAverage (mem_lowDegree_totalDegree fun x ↦ bitVal ℝ (f x))
  refine ⟨g, hg, q, hqdeg, fun k hk ↦ ?_⟩
  rw [hqeval k (by simpa using hk), layerAverage]
  have hne : ({x : BitString n | weight x = k} : Finset (BitString n)).Nonempty :=
    weightLayer_nonempty hk
  have hconst : ∀ x ∈ ({x : BitString n | weight x = k} : Finset (BitString n)),
      bitVal ℝ (f x) = bitVal ℝ (g k) := fun x hx ↦ by
    rw [← hg x, (mem_filter.1 hx).2]
  rw [expect_congr rfl hconst, expect_const hne]

/-- **Elementary linear degree lower bound**: every non-constant symmetric Boolean function on
`n` bits satisfies `n + 1 ≤ 2 * deg(f)`. -/
theorem succ_le_two_mul_degree_of_isSymmetric {n : ℕ} {f : BooleanFunction n}
    (hf : f.IsSymmetric) (hnc : ¬ Function.IsConst f) :
    n + 1 ≤ 2 * degree f := by
  obtain ⟨g, hg, q, hqdeg, hqeval⟩ := exists_univariate_poly_of_isSymmetric hf
  have hq0 : q ≠ 0 := by
    intro h0
    apply hnc
    intro x y
    have hx : bitVal ℝ (f x) = 0 := by
      rw [← hg x, ← hqeval (weight x) (weight_le_length x), h0, eval_zero]
    have hy : bitVal ℝ (f y) = 0 := by
      rw [← hg y, ← hqeval (weight y) (weight_le_length y), h0, eval_zero]
    cases hfx : f x <;> cases hfy : f y <;> simp_all
  have hq1 : q - 1 ≠ 0 := by
    intro h1
    have hq_eq : q = 1 := sub_eq_zero.1 h1
    apply hnc
    intro x y
    have hx : bitVal ℝ (f x) = 1 := by
      rw [← hg x, ← hqeval (weight x) (weight_le_length x), hq_eq, eval_one]
    have hy : bitVal ℝ (f y) = 1 := by
      rw [← hg y, ← hqeval (weight y) (weight_le_length y), hq_eq, eval_one]
    cases hfx : f x <;> cases hfy : f y <;> simp_all
  let r : ℝ[X] := q * (q - 1)
  have hr0 : r ≠ 0 := mul_ne_zero hq0 hq1
  have hrdeg : r.natDegree ≤ 2 * degree f := by
    have h1 : (q - 1).natDegree ≤ q.natDegree :=
      (natDegree_sub_le q 1).trans (by simp)
    exact (natDegree_mul_le).trans (by omega)
  have hroots : ∀ k ∈ range (n + 1), (k : ℝ) ∈ r.roots := fun k hk ↦ by
    rw [mem_roots hr0, IsRoot.def]
    simp only [r, eval_mul, eval_sub, eval_one, hqeval k (Nat.lt_succ_iff.1 (mem_range.1 hk))]
    cases g k <;> simp
  have hsub : (range (n + 1)).image (Nat.cast : ℕ → ℝ) ⊆ r.roots.toFinset := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := mem_image.1 ha
    exact Multiset.mem_toFinset.2 (hroots k hk)
  have hcard : n + 1 ≤ r.roots.card := by
    calc n + 1 = (range (n + 1)).card := (card_range _).symm
      _ = ((range (n + 1)).image (Nat.cast : ℕ → ℝ)).card :=
        (card_image_of_injective _ Nat.cast_injective).symm
      _ ≤ r.roots.toFinset.card := card_le_card hsub
      _ ≤ r.roots.card := Multiset.toFinset_card_le _
  exact hcard.trans ((card_roots' r).trans hrdeg)

/-! ### Forward differences and the von Zur Gathen–Roche prime bound -/

/-- Forward difference operator `Δ p(X) = p(X + 1) - p(X)` on univariate polynomials. -/
private noncomputable def fwdDiff (p : ℝ[X]) : ℝ[X] :=
  p.comp (X + 1) - p

/-- `Δ p` strictly drops degree for positive-degree polynomials, and vanishes on constants. -/
private theorem fwdDiff_natDegree_lt {p : ℝ[X]} (hp : 0 < p.natDegree) :
    (fwdDiff p).natDegree < p.natDegree := by
  have hx1 : (X + 1 : ℝ[X]) = X + C 1 := by rw [map_one]
  have hdegX : (X + 1 : ℝ[X]).natDegree = 1 := by rw [hx1, natDegree_X_add_C]
  have hleadX : (X + 1 : ℝ[X]).leadingCoeff = 1 := by rw [hx1, leadingCoeff_X_add_C]
  have hlead : (p.comp (X + 1)).leadingCoeff = p.leadingCoeff := by
    rw [leadingCoeff_comp (by omega), hleadX, one_pow, mul_one]
  have hdeg : (p.comp (X + 1)).natDegree = p.natDegree := by
    rw [natDegree_comp, hdegX, mul_one]
  have hpne : p ≠ 0 := by intro h; rw [h, natDegree_zero] at hp; omega
  have hcomp_ne : p.comp (X + 1) ≠ 0 := by intro h; rw [h, natDegree_zero] at hdeg; omega
  have h1 : (p.comp (X + 1)).degree = p.degree := by
    rw [degree_eq_natDegree hcomp_ne, degree_eq_natDegree hpne, hdeg]
  have hdeg_lt : (fwdDiff p).degree < p.degree := by
    rw [fwdDiff]
    exact h1 ▸ degree_sub_lt_left h1 hcomp_ne hlead
  rcases eq_or_ne (fwdDiff p) 0 with h0 | hne
  · rw [h0, natDegree_zero]
    exact hp
  · rw [degree_eq_natDegree hne, degree_eq_natDegree hpne] at hdeg_lt
    exact WithBot.coe_lt_coe.1 hdeg_lt

/-- `Δ p = 0` when `p.natDegree = 0`. -/
private theorem fwdDiff_eq_zero_of_natDegree_eq_zero {p : ℝ[X]} (hp : p.natDegree = 0) :
    fwdDiff p = 0 := by
  rw [eq_C_of_natDegree_eq_zero hp, fwdDiff, C_comp, sub_self]

/-- Iterated forward difference `Δ^m p` vanishes whenever `m > p.natDegree` (with `m ≥ 1`). -/
private theorem iterate_fwdDiff_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    ∀ p : ℝ[X], p.natDegree < m → fwdDiff^[m] p = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    intro p hp
    rw [Function.iterate_succ_apply]
    rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
    · rw [fwdDiff_eq_zero_of_natDegree_eq_zero h0]
      clear ih hp h0 hm
      induction m with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply, fwdDiff_eq_zero_of_natDegree_eq_zero natDegree_zero, ihk]
    · have hm1 : 1 ≤ m := by omega
      exact ih hm1 (fwdDiff p) (Nat.lt_of_lt_of_le (fwdDiff_natDegree_lt hpos) (by omega))

/-- Explicit binomial formula for the `m`-th forward difference evaluated at `a`. -/
private theorem eval_iterate_fwdDiff (m : ℕ) (p : ℝ[X]) (a : ℝ) :
    (fwdDiff^[m] p).eval a =
      ∑ i ∈ range (m + 1), (-1 : ℝ) ^ (m - i) * (m.choose i : ℝ) * p.eval (a + i) := by
  induction m generalizing p a with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', fwdDiff, eval_sub, eval_comp, eval_add, eval_X, eval_one,
      ih p (a + 1), ih p a]
    -- Split the `i = m + 1` and `i = 0` boundary terms and apply Pascal's identity.
    conv_rhs =>
      rw [sum_range_succ, sum_range_succ', Nat.choose_self, Nat.choose_zero_right, Nat.sub_self,
        Nat.sub_zero, pow_zero, Nat.cast_one, one_mul, one_mul, Nat.cast_zero, add_zero]
    rw [show (∑ i ∈ range (m + 1),
        (-1 : ℝ) ^ (m - i) * (m.choose i : ℝ) * p.eval (a + 1 + ↑i)) =
        (∑ i ∈ range m,
          (-1 : ℝ) ^ (m - i) * (m.choose i : ℝ) * p.eval (a + 1 + ↑i)) +
        (-1 : ℝ) ^ (m - m) * (m.choose m : ℝ) * p.eval (a + 1 + ↑m) from sum_range_succ _ _]
    rw [show (∑ i ∈ range (m + 1),
        (-1 : ℝ) ^ (m - i) * (m.choose i : ℝ) * p.eval (a + ↑i)) =
        (∑ i ∈ range m,
          (-1 : ℝ) ^ (m - (i + 1)) * (m.choose (i + 1) : ℝ) * p.eval (a + ↑(i + 1))) +
        (-1 : ℝ) ^ (m - 0) * (m.choose 0 : ℝ) * p.eval (a + ↑(0 : ℕ)) from sum_range_succ' _ _]
    have hmid :
        (∑ i ∈ range m, (-1 : ℝ) ^ (m - i) * (m.choose i : ℝ) * p.eval (a + 1 + ↑i)) -
        (∑ i ∈ range m,
          (-1 : ℝ) ^ (m - (i + 1)) * (m.choose (i + 1) : ℝ) * p.eval (a + ↑(i + 1))) =
        ∑ i ∈ range m,
          (-1 : ℝ) ^ (m + 1 - (i + 1)) * ((m + 1).choose (i + 1) : ℝ) * p.eval (a + ↑(i + 1)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i hi ↦ ?_
      have him : i < m := mem_range.1 hi
      have harg : a + 1 + (i : ℝ) = a + ((i + 1 : ℕ) : ℝ) := by push_cast; ring
      have hpow : (-1 : ℝ) ^ (m - i) = -((-1 : ℝ) ^ (m - (i + 1))) := by
        rw [show m - i = (m - (i + 1)) + 1 by omega, pow_succ]
        ring
      have hsub_eq : m + 1 - (i + 1) = m - i := by omega
      have hpas : ((m + 1).choose (i + 1) : ℝ) = (m.choose i : ℝ) + (m.choose (i + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ m i
      rw [harg, hsub_eq, hpas, hpow]
      ring
    have hend1 : (-1 : ℝ) ^ (m - m) * (m.choose m : ℝ) * p.eval (a + 1 + ↑m) =
        p.eval (a + ((m + 1 : ℕ) : ℝ)) := by
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, Nat.cast_add]
      ring_nf
    have hend0 : -((-1 : ℝ) ^ (m - 0) * (m.choose 0 : ℝ) * p.eval (a + ↑(0 : ℕ))) =
        (-1 : ℝ) ^ (m + 1) * p.eval a := by
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
        add_zero, pow_succ]
      ring
    linarith [hmid, hend1, hend0]

/-- In `ZMod p` for prime `p`, `C(p - 1, i) = (-1)^i` for all `i < p`. -/
private theorem choose_pred_prime_zmod {p : ℕ} (hp : p.Prime) :
    ∀ i < p, ((p - 1).choose i : ZMod p) = (-1 : ZMod p) ^ i := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have hsum : ((p - 1).choose i : ZMod p) + ((p - 1).choose (i + 1) : ZMod p) = 0 := by
      have hpas : (p - 1).choose i + (p - 1).choose (i + 1) = p.choose (i + 1) := by
        have hp1 : (p - 1).succ = p := Nat.sub_add_cancel hp.one_le
        simpa only [hp1] using (Nat.choose_succ_succ (p - 1) i).symm
      rw [← Nat.cast_add, hpas, ZMod.natCast_eq_zero_iff]
      exact hp.dvd_choose_self (by omega) hi
    have hih := ih (by omega)
    rw [hih] at hsum
    rw [pow_succ]
    calc ((p - 1).choose (i + 1) : ZMod p)
        = -((-1 : ZMod p) ^ i) := eq_neg_of_add_eq_zero_right hsum
      _ = (-1 : ZMod p) ^ i * (-1) := by ring

/-- In `ZMod p` for prime `p`, `(-1)^(p - 1) = 1`. -/
private theorem neg_one_pow_prime_sub_one_zmod {p : ℕ} (hp : p.Prime) :
    (-1 : ZMod p) ^ (p - 1) = 1 := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · decide
  · have heven : p - 1 = 2 * ((p - 1) / 2) := by omega
    rw [heven, pow_mul]
    norm_num

/-- **von Zur Gathen–Roche prime degree lower bound**: for every non-constant symmetric Boolean
function `f` on `n` bits and every prime `p ≤ n + 1`, `p - 1 ≤ deg(f)`. -/
theorem prime_sub_one_le_degree_of_isSymmetric {n p : ℕ} {f : BooleanFunction n}
    (hf : f.IsSymmetric) (hnc : ¬ Function.IsConst f) (hp : p.Prime) (hpn : p ≤ n + 1) :
    p - 1 ≤ degree f := by
  by_contra hlt
  push Not at hlt
  obtain ⟨g, hg, q, hqdeg, hqeval⟩ := exists_univariate_poly_of_isSymmetric hf
  have hpm : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hzero := iterate_fwdDiff_eq_zero hpm q (hqdeg.trans_lt hlt)
  -- For every window `[a, a + p - 1] ⊆ [0, n]`, `g` is constant on the window.
  have hwin (a : ℕ) (ha : a + (p - 1) ≤ n) :
      ∀ i < p, g (a + i) = g a := by
    have hev : ∑ i ∈ range p, (-1 : ℝ) ^ (p - 1 - i) * ((p - 1).choose i : ℝ) *
        (bitVal ℝ (g (a + i))) = 0 := by
      have h1 := eval_iterate_fwdDiff (p - 1) q (a : ℝ)
      rw [hzero, eval_zero, show p - 1 + 1 = p by omega] at h1
      calc ∑ i ∈ range p, (-1 : ℝ) ^ (p - 1 - i) * ((p - 1).choose i : ℝ) *
              bitVal ℝ (g (a + i))
          = ∑ i ∈ range p, (-1 : ℝ) ^ (p - 1 - i) * ((p - 1).choose i : ℝ) *
              q.eval ((a : ℝ) + (i : ℝ)) := by
            refine sum_congr rfl fun i hi ↦ ?_
            have hip : i < p := mem_range.1 hi
            rw [← Nat.cast_add, hqeval (a + i) (by omega)]
        _ = 0 := h1.symm
    have hev_int : ∑ i ∈ range p, (-1 : ℤ) ^ (p - 1 - i) * ((p - 1).choose i : ℤ) *
        ((g (a + i)).toNat : ℤ) = 0 := by
      have hcast : ((∑ i ∈ range p, (-1 : ℤ) ^ (p - 1 - i) * ((p - 1).choose i : ℤ) *
          ((g (a + i)).toNat : ℤ) : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by
        rw [Int.cast_zero, ← hev]
        push_cast
        refine sum_congr rfl fun i _ ↦ ?_
        cases g (a + i) <;> simp
      exact Int.cast_injective hcast
    have hzmod : ((∑ i ∈ range p, (g (a + i)).toNat : ℕ) : ZMod p) = 0 := by
      have h2 : ((∑ i ∈ range p, (-1 : ℤ) ^ (p - 1 - i) * ((p - 1).choose i : ℤ) *
          ((g (a + i)).toNat : ℤ) : ℤ) : ZMod p) = 0 := by
        rw [hev_int, Int.cast_zero]
      rw [← h2]
      push_cast
      refine sum_congr rfl fun i hi ↦ ?_
      have hip : i < p := mem_range.1 hi
      rw [choose_pred_prime_zmod hp i hip, ← pow_add,
        show p - 1 - i + i = p - 1 by omega, neg_one_pow_prime_sub_one_zmod hp, one_mul]
    have hdvd : p ∣ ∑ i ∈ range p, (g (a + i)).toNat :=
      (ZMod.natCast_eq_zero_iff _ _).1 hzmod
    have hsum_le : ∑ i ∈ range p, (g (a + i)).toNat ≤ p := by
      calc ∑ i ∈ range p, (g (a + i)).toNat ≤ ∑ _i ∈ range p, 1 :=
            sum_le_sum fun i _ ↦ by cases g (a + i) <;> simp
        _ = p := by simp
    obtain ⟨c, hc⟩ := hdvd
    have hc_cases : c = 0 ∨ c = 1 := by
      have hp0 := hp.pos
      rcases c with _ | _ | c'
      · exact Or.inl rfl
      · exact Or.inr rfl
      · nlinarith
    rcases hc_cases with rfl | rfl
    · simp only [mul_zero] at hc
      have hall0 : ∀ i ∈ range p, g (a + i) = false := fun i hi ↦ by
        have h0 := (sum_eq_zero_iff.1 hc) i hi
        cases h : g (a + i) <;> simp_all
      intro i hi
      have h0 := hall0 0 (mem_range.2 hp.pos)
      rw [add_zero] at h0
      rw [hall0 i (mem_range.2 hi), h0]
    · simp only [mul_one] at hc
      have hall1 : ∀ i ∈ range p, g (a + i) = true := fun i hi ↦ by
        by_contra hne
        have hf0 : (g (a + i)).toNat = 0 := by cases h : g (a + i) <;> simp_all
        have hstrict : ∑ j ∈ range p, (g (a + j)).toNat < ∑ _j ∈ range p, 1 :=
          sum_lt_sum (fun j _ ↦ by cases g (a + j) <;> simp)
            ⟨i, hi, by simp [hf0]⟩
        simp only [sum_const, card_range, smul_eq_mul, mul_one] at hstrict
        omega
      intro i hi
      have h0 := hall1 0 (mem_range.2 hp.pos)
      rw [add_zero] at h0
      rw [hall1 i (mem_range.2 hi), h0]
  -- Overlapping windows of length `p ≥ 2` force `g` to be constant on `[0, n]`.
  have hstep (k : ℕ) (hk : k < n) : g (k + 1) = g k := by
    let a := min k (n + 1 - p)
    have ha : a + (p - 1) ≤ n := by have := hp.two_le; omega
    have hka : k - a < p := by have := hp.two_le; omega
    have hk1a : k + 1 - a < p := by have := hp.two_le; omega
    have h1 := hwin a ha (k - a) hka
    have h2 := hwin a ha (k + 1 - a) hk1a
    rw [show a + (k - a) = k by omega] at h1
    rw [show a + (k + 1 - a) = k + 1 by omega] at h2
    exact h2.trans h1.symm
  have hgconst : ∀ k ≤ n, g k = g 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; rw [hstep k (by omega), ih (by omega)]
  exact hnc fun x y ↦ by
    rw [← hg x, ← hg y, hgconst _ (weight_le_length x), hgconst _ (weight_le_length y)]

/-- **Asymptotic von Zur Gathen–Roche theorem (`prop:basic_facts` (9))**: for every `ε > 0`,
there exists `N` such that every non-constant symmetric Boolean function on `n ≥ N` bits has
`deg(f) ≥ (1 - ε) * n`, i.e., `deg(f) = n - o(n)`. -/
theorem degree_symmetric_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ f : BooleanFunction n,
      f.IsSymmetric → ¬ Function.IsConst f → (1 - ε) * (n : ℝ) ≤ (degree f : ℝ) := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨0, fun n _ f _ _ ↦ ?_⟩
    have hnonpos : (1 - ε) * (n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg n)
    exact hnonpos.trans (Nat.cast_nonneg _)
  · push Not at hε1
    set δ := ε / 2 with hδ_eq
    have hδ0 : 0 < δ := half_pos hε
    have hc : 0 < 1 - δ := by linarith
    -- Obtain `ψ(x) / x → 1` directly from `TauCeti.LSeries.wienerIkehara` applied to `Λ`.
    have hres : ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 1) =
        fun n ↦ ArithmeticFunction.vonMangoldt n := by
      funext n
      simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 1]
    have hF : ∀ s : ℂ, 1 < s.re →
        LSeriesHasSum (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s
          (LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s) := fun s hs ↦
      (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).LSeriesHasSum
    have hGF : ∀ s : ℂ, 1 < s.re →
        ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (1 : ZMod 1) s =
          LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s - ((1 : ℝ) : ℂ) / (s - 1) := by
      intro s hs
      have h := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux
        (isUnit_one (M := ZMod 1)) hs
      simpa [hres, Nat.totient_one] using h
    have hwi := TauCeti.LSeries.wienerIkehara
      (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg) hF
      (ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux (1 : ZMod 1)) hGF
    have hpsi_eq (x : ℝ) :
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n = Chebyshev.psi x := by
      rw [Chebyshev.psi]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have htend : Filter.Tendsto (fun x : ℝ ↦ x⁻¹ * Chebyshev.psi x) Filter.atTop (nhds 1) := by
      simpa only [hpsi_eq] using hwi
    have hlo : ∀ᶠ x : ℝ in Filter.atTop, 1 - δ / 4 < x⁻¹ * Chebyshev.psi x :=
      (tendsto_order.1 htend).1 (1 - δ / 4) (by linarith)
    have hhi : ∀ᶠ x : ℝ in Filter.atTop,
        ((1 - δ) * x)⁻¹ * Chebyshev.psi ((1 - δ) * x) < 1 + δ / 4 :=
      (Filter.tendsto_id.const_mul_atTop hc).eventually
        ((tendsto_order.1 htend).2 (1 + δ / 4) (by linarith))
    let M : ℝ := max (max 1 ((2 : ℝ) / ε)) ((32 / δ) ^ (4 : ℕ))
    have hcast_tend : Filter.Tendsto (Nat.cast : ℕ → ℝ) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.2 fun b ↦
        ⟨Nat.ceil b, fun n hn ↦ (Nat.le_ceil b).trans (by exact_mod_cast hn)⟩
    have hnat : ∀ᶠ n : ℕ in Filter.atTop,
        1 - δ / 4 < (n : ℝ)⁻¹ * Chebyshev.psi (n : ℝ) ∧
        ((1 - δ) * (n : ℝ))⁻¹ * Chebyshev.psi ((1 - δ) * (n : ℝ)) < 1 + δ / 4 ∧
        M ≤ (n : ℝ) := by
      have h1 := hcast_tend.eventually hlo
      have h2 := hcast_tend.eventually hhi
      have h3 := hcast_tend.eventually (Filter.eventually_ge_atTop M)
      filter_upwards [h1, h2, h3] with n hn1 hn2 hn3
      exact ⟨hn1, hn2, hn3⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hnat
    refine ⟨N, fun n hn f hf hnc ↦ ?_⟩
    obtain ⟨h1, h2, hbig⟩ := hN n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hbig
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hbigε : (2 : ℝ) / ε ≤ (n : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hbig
    have hbigδ : (32 / δ) ^ (4 : ℕ) ≤ (n : ℝ) := le_trans (le_max_right _ _) hbig
    have hpsi_lo : (1 - δ / 4) * (n : ℝ) < Chebyshev.psi (n : ℝ) := by
      have := mul_lt_mul_of_pos_left h1 hn0
      rw [← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul] at this
      linarith
    have hpsi_hi : Chebyshev.psi ((1 - δ) * (n : ℝ)) < (1 + δ / 4) * ((1 - δ) * (n : ℝ)) := by
      have hcx : 0 < (1 - δ) * (n : ℝ) := mul_pos hc hn0
      have := mul_lt_mul_of_pos_left h2 hcx
      rw [← mul_assoc, mul_inv_cancel₀ hcx.ne', one_mul] at this
      linarith
    -- Bound `ψ(n) - θ(n) ≤ 2 √n log n ≤ (δ / 4) * n`.
    have hdiff : Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) ≤ (δ / 4) * (n : ℝ) := by
      have habs := (le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hn1)
      have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) / (1 / 4) :=
        Real.log_le_rpow_div hn0.le (by norm_num)
      have hpow : 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ 8 * (n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        calc 2 * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)
            ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ) / (1 / 4)) := by
              gcongr
          _ = 8 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
          _ = 8 * (n : ℝ) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_add hn0]
              norm_num
      have hr4 : 32 / δ ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
        have h1' : (32 / δ) ^ (4 : ℕ) ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
          have hrhs : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (n : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
            norm_num
          rw [hrhs]
          exact hbigδ
        exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Real.rpow_nonneg hn0.le _) h1'
      have hmul : 8 * (n : ℝ) ^ (3 / 4 : ℝ) ≤ (δ / 4) * (n : ℝ) := by
        have h32 : 32 ≤ δ * (n : ℝ) ^ (1 / 4 : ℝ) := by linarith [(div_le_iff₀ hδ0).1 hr4]
        have hmul' := mul_le_mul_of_nonneg_right h32 (Real.rpow_nonneg hn0.le (3 / 4 : ℝ))
        have hadd : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) := by
          rw [← Real.rpow_add hn0]
          norm_num
        nlinarith
      exact habs.trans (hpow.trans hmul)
    have hθ_lt : Chebyshev.theta ((1 - δ) * (n : ℝ)) < Chebyshev.theta (n : ℝ) := by
      have hle := Chebyshev.theta_le_psi ((1 - δ) * (n : ℝ))
      have hδ2 : 0 < δ * δ * (n : ℝ) := mul_pos (mul_pos hδ0 hδ0) hn0
      nlinarith
    have hsub : (Finset.Ioc 0 ⌊(1 - δ) * (n : ℝ)⌋₊).filter Nat.Prime ⊆
        (Finset.Ioc 0 n).filter Nat.Prime := by
      intro p hp
      obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp0, hple⟩ := Finset.mem_Ioc.1 hpI
      refine Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hp0, ?_⟩, hpp⟩
      exact hple.trans (Nat.floor_le_of_le (by nlinarith))
    have hne : (Finset.Ioc 0 ⌊(1 - δ) * (n : ℝ)⌋₊).filter Nat.Prime ≠
        (Finset.Ioc 0 n).filter Nat.Prime := by
      intro heq
      have hteq : Chebyshev.theta ((1 - δ) * (n : ℝ)) = Chebyshev.theta (n : ℝ) := by
        simp only [Chebyshev.theta, Nat.floor_natCast, heq]
      linarith
    obtain ⟨p, hp_mem, hp_nmem⟩ :=
      Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
    obtain ⟨hpI, hp⟩ := Finset.mem_filter.1 hp_mem
    obtain ⟨hp0, hpn⟩ := Finset.mem_Ioc.1 hpI
    have hp_gt : ⌊(1 - δ) * (n : ℝ)⌋₊ < p := by
      by_contra hle
      push Not at hle
      exact hp_nmem (Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hp0, hle⟩, hp⟩)
    have hp_real : (1 - δ) * (n : ℝ) < (p : ℝ) := by
      have hlt : ⌊(1 - δ) * (n : ℝ)⌋₊ + 1 ≤ p := hp_gt
      exact (Nat.lt_floor_add_one ((1 - δ) * (n : ℝ))).trans_le (by exact_mod_cast hlt)
    have hdeg : p - 1 ≤ degree f := prime_sub_one_le_degree_of_isSymmetric hf hnc hp (by omega)
    have hdeg_real : (p : ℝ) - 1 ≤ (degree f : ℝ) := by
      have hp1 := hp.one_le
      exact_mod_cast hdeg
    have hεn : 2 ≤ ε * (n : ℝ) := by linarith [(div_le_iff₀ hε).1 hbigε]
    have hδn : 1 ≤ δ * (n : ℝ) := by rw [hδ_eq]; linarith
    have hsplit : (1 - ε) * (n : ℝ) = (1 - δ) * (n : ℝ) - δ * (n : ℝ) := by rw [hδ_eq]; ring
    linarith

end Papers.arxiv_2209_08042
