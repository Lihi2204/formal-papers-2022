module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Anshelevich, Austin Pritchett,
   "Product of exponentials concentrates around the exponential of the sum", arXiv:2207.00613v2,
   https://arxiv.org/abs/2207.00613. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00613.ProductSet

/-!
# One-Dimensional Curve Descriptions for Commutator-Eigenvector and Triangular Matrix Pairs

Formalizes the Appendix Section A remarks (`Revision3-arXiv.tex:803-808`) of Michael Anshelevich
and Austin Pritchett, *Product of exponentials concentrates around the exponential of the sum*
(`arXiv:2207.00613v2`) by proving the one-dimensional real-segment descriptions of
`productClosureSet A B` under real-scalar conditions (`[A, B] = s • B` with `s : ℝ` and upper
triangular / diagonal pairs with `a - b ∈ ℝ`), generalizing the algebraic product formula
`wordExpProd_of_commutator_smul_complex` to all `s : ℂ`, and supplying counterexamples over `ℂ`
showing that the one-dimensional curve remark fails when `s ∈ ℂ \ ℝ` or `a - b ∈ ℂ \ ℝ`.

## Main declarations

* `Papers.«arxiv-2207.00613».wordExpProd_of_commutator_smul`,
  `Papers.«arxiv-2207.00613».wordExpProd_of_commutator_smul_complex`: closed-form product formulas
  for `wordExpProd A B w` when `A * B - B * A = s • B` over `ℝ` and `ℂ`.
* `Papers.«arxiv-2207.00613».productClosureSet_of_commutator_smul`: characterization of
  `productClosureSet A B` as `{exp (α • B) * exp A | α ∈ [min 1 (exp s), max 1 (exp s)]}` for
  real `s : ℝ`.
* `Papers.«arxiv-2207.00613».productClosureSet_upperTriangular_diagonal_of_sub_real`,
  `Papers.«arxiv-2207.00613».productClosureSet_upperTriangular_diagonal`,
  `Papers.«arxiv-2207.00613».productClosureSet_upperTriangular_diagonal_endpoints`: curve
  characterization and endpoints for `A = ![![x, 1], ![0, x]]` and `B = ![![a, 0], ![0, b]]`
  when `a - b ∈ ℝ` (in particular for real `a b : ℝ`).
* `Papers.«arxiv-2207.00613».erratum_remark_commutator_smul_complex_counterexample`,
  `Papers.«arxiv-2207.00613».erratum_remark_commutator_smul_complex_distinct_counterexample`,
  `Papers.«arxiv-2207.00613».erratum_remark_upperTriangular_diagonal_complex_counterexample`:
  machine-checked counterexamples refuting the one-dimensional curve remark over `ℂ` when
  `s ∈ ℂ \ ℝ` or `a - b ∈ ℂ \ ℝ`.

## Source correspondence

* `Revision3-arXiv.tex:803` (`[A, B] = s B`) -> `wordExpProd_of_commutator_smul`,
  `wordExpProd_of_commutator_smul_complex`, `productClosureSet_of_commutator_smul`,
  `erratum_remark_commutator_smul_complex_counterexample`
* `Revision3-arXiv.tex:805-808` (`A = [[x, 1], [0, x]]`, `B = [[a, 0], [0, b]]`) ->
  `productClosureSet_upperTriangular_diagonal_of_sub_real`,
  `productClosureSet_upperTriangular_diagonal`,
  `productClosureSet_upperTriangular_diagonal_endpoints`,
  `erratum_remark_upperTriangular_diagonal_complex_counterexample`

## Formalization notes

In `Revision3-arXiv.tex:797-809`, the paper states the closing Remark in the ambient setting of
`M_d(ℂ)` without restricting the scalar `s` in `[A, B] = s B` or the diagonal difference `a - b`
to `ℝ`. While the algebraic product formula `wordExpProd_of_commutator_smul_complex` holds for
every `s : ℂ`, the one-dimensional curve claim fails for non-real scalars (`s = 2πi`, `s = πi`, or
`a = 2πi, b = 0`): `productClosureSet A B` contains non-collinear matrices outside any real affine
line and outside `{exp (α • B) * exp A | α : ℝ}`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_00613

open Finset Filter Topology

section CommutatorCurves

/-- **Word product formula when `[A, B] = s • B` (`Revision3-arXiv.tex:803`)**:
for `0 < n` and `w : BalancedWord2 n`, `wordExpProd A B w` factors as
`exp (((1 / n) * ∑ i with w.letter i = .B, exp (s * (prefixCountA w i / n))) • B) * exp A`. -/
theorem wordExpProd_of_commutator_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {A B : 𝔸} {s : ℝ} (hs : A * B - B * A = s • B) {n : ℕ} (hn : 0 < n)
    (w : BalancedWord2 n) :
    wordExpProd A B w =
      NormedSpace.exp
        (((1 / (n : ℝ)) * ∑ i ∈ Finset.univ.filter (fun j : Fin (2 * n) ↦ w.letter j = .B),
          Real.exp (s * ((prefixCountA w i.val : ℝ) / (n : ℝ)))) • B) * NormedSpace.exp A := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let L : List 𝔸 := List.ofFn fun i : Fin (2 * n) ↦
    NormedSpace.exp (((n : ℝ)⁻¹) • (w.letter i).select A B)
  let bC : ℕ → ℝ := fun j ↦ ∑ m ∈ Finset.range j, if hm : m < 2 * n then
    if w.letter ⟨m, hm⟩ = .B then Real.exp (s * ((prefixCountA w m : ℝ) / (n : ℝ))) else 0 else 0
  have hpref : ∀ j ≤ 2 * n, (L.take j).prod = NormedSpace.exp (((1 / (n : ℝ)) * bC j) • B) *
      NormedSpace.exp (((prefixCountA w j : ℝ) / (n : ℝ)) • A) := fun j hj ↦ by
    induction j with
    | zero => simp [bC, prefixCountA_zero]
    | succ k ih =>
      have hk : k < 2 * n := Nat.lt_of_succ_le hj
      rw [List.take_succ_eq_append_getElem (by simp [L, hk]), List.prod_append, List.prod_cons,
        List.prod_nil, mul_one, ih hk.le, (by simp [L] : L[k]'(by simp [L, hk]) =
          NormedSpace.exp (((n : ℝ)⁻¹) • (w.letter ⟨k, hk⟩).select A B))]
      have hbc : bC (k + 1) = bC k + if w.letter ⟨k, hk⟩ = .B then
          Real.exp (s * ((prefixCountA w k : ℝ) / (n : ℝ))) else 0 := by
        dsimp [bC]; rw [Finset.sum_range_succ]; simp [hk]
      rw [hbc, prefixCountA_succ w hk]
      cases hlet : w.letter ⟨k, hk⟩
      · simp only [Letter2.select_A, reduceCtorEq, ↓reduceIte, add_zero]
        rw [mul_assoc, ← NormedSpace.exp_add_of_commute
          ((Commute.refl A).smul_left _ |>.smul_right _)]
        congr 3; push_cast; rw [← add_smul]; congr 1; field_simp [hnpos.ne']
      · simp only [Letter2.select_B, ↓reduceIte]
        have hconj :=
          (exp_conj_of_commutator_smul hs ((prefixCountA w k : ℝ) / (n : ℝ)) (n : ℝ)⁻¹).2
        have hswap : NormedSpace.exp (((prefixCountA w k : ℝ) / (n : ℝ)) • A) *
              NormedSpace.exp (((n : ℝ)⁻¹) • B) =
            NormedSpace.exp
                ((Real.exp (((prefixCountA w k : ℝ) / (n : ℝ)) * s) * (n : ℝ)⁻¹) • B) *
              NormedSpace.exp (((prefixCountA w k : ℝ) / (n : ℝ)) • A) := by
          rw [← hconj, mul_assoc, mul_assoc, ← NormedSpace.exp_add_of_commute
            (Commute.refl (((prefixCountA w k : ℝ) / (n : ℝ)) • A)).neg_left,
            neg_add_cancel, NormedSpace.exp_zero, mul_one]
        rw [mul_assoc (NormedSpace.exp _), hswap, ← mul_assoc,
          ← NormedSpace.exp_add_of_commute ((Commute.refl B).smul_left _ |>.smul_right _),
          ← add_smul]
        congr 3; rw [mul_comm s]; ring
  have hfull := hpref (2 * n) le_rfl
  rw [List.take_of_length_le (by simp [L]), prefixCountA_two_mul, div_self hnpos.ne', one_smul]
    at hfull
  rw [wordExpProd_def]; change L.prod = _; rw [hfull]; congr 3
  dsimp [bC]
  rw [← Fin.sum_univ_eq_sum_range]
  have hsum1 : (∑ i : Fin (2 * n), if hi : i.val < 2 * n then
      if w.letter ⟨i.val, hi⟩ = .B then
        Real.exp (s * ((prefixCountA w i.val : ℝ) / (n : ℝ))) else 0 else 0) =
      ∑ i : Fin (2 * n), if w.letter i = .B then
        Real.exp (s * ((prefixCountA w i.val : ℝ) / (n : ℝ))) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  rw [hsum1, ← Finset.sum_filter]

/-- **Complex word product formula when `[A, B] = s • B` (`Revision3-arXiv.tex:803`)**:
for any complete complex normed algebra `𝔸`, `s : ℂ`, `0 < n`, and `w : BalancedWord2 n`,
`wordExpProd A B w` factors as
`exp (((1 / n) * ∑ i with w.letter i = .B, Complex.exp (s * (prefixCountA w i / n))) • B) * exp A`.
-/
theorem wordExpProd_of_commutator_smul_complex {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] {A B : 𝔸} {s : ℂ} (hs : A * B - B * A = s • B) {n : ℕ} (hn : 0 < n)
    (w : BalancedWord2 n) :
    wordExpProd A B w =
      NormedSpace.exp
        (((1 / (n : ℂ)) * ∑ i ∈ Finset.univ.filter (fun j : Fin (2 * n) ↦ w.letter j = .B),
          Complex.exp (s * ((prefixCountA w i.val : ℂ) / (n : ℂ)))) • B) * NormedSpace.exp A := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hnpos : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsmul (r : ℝ) (X : 𝔸) : r • X = (r : ℂ) • X := by
    rw [← one_smul ℂ X, ← smul_assoc, Complex.real_smul, mul_one, one_smul]
  let L : List 𝔸 := List.ofFn fun i : Fin (2 * n) ↦
    NormedSpace.exp (((n : ℂ)⁻¹) • (w.letter i).select A B)
  let bC : ℕ → ℂ := fun j ↦ ∑ m ∈ Finset.range j, if hm : m < 2 * n then
    if w.letter ⟨m, hm⟩ = .B then Complex.exp (s * ((prefixCountA w m : ℂ) / (n : ℂ)))
    else 0 else 0
  have hpref : ∀ j ≤ 2 * n, (L.take j).prod = NormedSpace.exp (((1 / (n : ℂ)) * bC j) • B) *
      NormedSpace.exp (((prefixCountA w j : ℂ) / (n : ℂ)) • A) := fun j hj ↦ by
    induction j with
    | zero => simp [bC, prefixCountA_zero]
    | succ k ih =>
      have hk : k < 2 * n := Nat.lt_of_succ_le hj
      rw [List.take_succ_eq_append_getElem (by simp [L, hk]), List.prod_append, List.prod_cons,
        List.prod_nil, mul_one, ih hk.le, (by simp [L] : L[k]'(by simp [L, hk]) =
          NormedSpace.exp (((n : ℂ)⁻¹) • (w.letter ⟨k, hk⟩).select A B))]
      have hbc : bC (k + 1) = bC k + if w.letter ⟨k, hk⟩ = .B then
          Complex.exp (s * ((prefixCountA w k : ℂ) / (n : ℂ))) else 0 := by
        dsimp [bC]; rw [Finset.sum_range_succ]; simp [hk]
      rw [hbc, prefixCountA_succ w hk]
      cases hlet : w.letter ⟨k, hk⟩
      · simp only [Letter2.select_A, reduceCtorEq, ↓reduceIte, add_zero]
        rw [mul_assoc, ← NormedSpace.exp_add_of_commute
          ((Commute.refl A).smul_left _ |>.smul_right _)]
        congr 3; push_cast; rw [← add_smul]; congr 1; field_simp [hnpos]
      · simp only [Letter2.select_B, ↓reduceIte]
        have hconj :=
          (exp_conj_of_commutator_smul_complex hs ((prefixCountA w k : ℂ) / (n : ℂ)) (n : ℂ)⁻¹).2
        have hswap : NormedSpace.exp (((prefixCountA w k : ℂ) / (n : ℂ)) • A) *
              NormedSpace.exp (((n : ℂ)⁻¹) • B) =
            NormedSpace.exp
                ((Complex.exp (((prefixCountA w k : ℂ) / (n : ℂ)) * s) * (n : ℂ)⁻¹) • B) *
              NormedSpace.exp (((prefixCountA w k : ℂ) / (n : ℂ)) • A) := by
          rw [← hconj, mul_assoc, mul_assoc, ← NormedSpace.exp_add_of_commute
            (Commute.refl (((prefixCountA w k : ℂ) / (n : ℂ)) • A)).neg_left,
            neg_add_cancel, NormedSpace.exp_zero, mul_one]
        rw [mul_assoc (NormedSpace.exp _), hswap, ← mul_assoc,
          ← NormedSpace.exp_add_of_commute ((Commute.refl B).smul_left _ |>.smul_right _),
          ← add_smul]
        congr 3; rw [mul_comm s]; ring
  have hfull := hpref (2 * n) le_rfl
  rw [List.take_of_length_le (by simp [L]), prefixCountA_two_mul, div_self hnpos, one_smul]
    at hfull
  have hL : wordExpProd A B w = L.prod := by
    rw [wordExpProd_def]; congr 1; dsimp [L]; congr 1; funext i
    rw [hsmul, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [hL, hfull]; congr 3
  dsimp [bC]; rw [← Fin.sum_univ_eq_sum_range]
  have hsum1 : (∑ i : Fin (2 * n), if hi : i.val < 2 * n then
      if w.letter ⟨i.val, hi⟩ = .B then
        Complex.exp (s * ((prefixCountA w i.val : ℂ) / (n : ℂ))) else 0 else 0) =
      ∑ i : Fin (2 * n), if w.letter i = .B then
        Complex.exp (s * ((prefixCountA w i.val : ℂ) / (n : ℂ))) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  rw [hsum1, ← Finset.sum_filter]

private def blockWord2 {n k : ℕ} (hk : k ≤ n) : BalancedWord2 n where
  letter i := if i.val < k ∨ k + n ≤ i.val then .A else .B
  card_A := by
    let f : Fin n → Fin (2 * n) := fun m ↦
      if m.val < k then ⟨m.val, by omega⟩ else ⟨m.val + n, by omega⟩
    have hf : Function.Injective f := fun a b h ↦ by
      have ha := a.isLt; have hb := b.isLt
      have hv := congrArg Fin.val h
      by_cases ha_lt : a.val < k <;> by_cases hb_lt : b.val < k <;>
        simp [f, ha_lt, hb_lt] at hv <;> exact Fin.ext (by omega)
    have himg : (Finset.univ.filter fun i : Fin (2 * n) ↦
        (if i.val < k ∨ k + n ≤ i.val then Letter2.A else .B) = .A) = Finset.univ.image f := by
      ext i; simp only [mem_filter, mem_univ, true_and, ite_eq_left_iff, reduceCtorEq,
        imp_false, Decidable.not_not, mem_image, Fin.ext_iff, f]
      constructor
      · rintro (h | h)
        · exact ⟨⟨i.val, by omega⟩, by simp [h]⟩
        · exact ⟨⟨i.val - n, by omega⟩, by simp [show ¬ i.val - n < k by omega]; omega⟩
      · rintro ⟨m, hm⟩
        have hm' := m.isLt
        by_cases hm_lt : m.val < k <;> simp [hm_lt] at hm <;> omega
    rw [himg, card_image_of_injective _ hf, card_univ, Fintype.card_fin]

private lemma prefixCountA_blockWord2 {n k : ℕ} (hk : k ≤ n) {j : ℕ} (hj1 : k ≤ j)
    (hj2 : j < k + n) : prefixCountA (blockWord2 hk) j = k := by
  let f : Fin k → Fin (2 * n) := fun m ↦ ⟨m.val, by omega⟩
  have hf : Function.Injective f := fun a b h ↦ by
    have hv := congrArg Fin.val h; simp only [f] at hv; exact Fin.ext hv
  have himg : (Finset.univ.filter fun i : Fin (2 * n) ↦
      i.val < j ∧ (blockWord2 hk).letter i = .A) = Finset.univ.image f := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_image, Fin.ext_iff, f, blockWord2,
      ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not]
    constructor
    · rintro ⟨hij, hA⟩
      have hi_lt : i.val < k := by rcases hA with h | h <;> omega
      exact ⟨⟨i.val, hi_lt⟩, rfl⟩
    · rintro ⟨m, hm⟩
      have hm' := m.isLt
      exact ⟨by omega, Or.inl (by omega)⟩
  rw [prefixCountA_def, himg, card_image_of_injective _ hf, card_univ, Fintype.card_fin]

/-- **Curve description when `[A, B] = s • B` (`Revision3-arXiv.tex:803`)**:
`\mathcal{S}` is the compact one-dimensional curve
`{exp (α • B) * exp A | α ∈ [min 1 (exp s), max 1 (exp s)]}`
joining `exp B * exp A` (`α = 1`) and `exp A * exp B` (`α = exp s`). -/
theorem productClosureSet_of_commutator_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {A B : 𝔸} {s : ℝ} (hs : A * B - B * A = s • B) :
    productClosureSet A B = {M : 𝔸 | ∃ α ∈ Set.Icc (min 1 (Real.exp s)) (max 1 (Real.exp s)),
        M = NormedSpace.exp (α • B) * NormedSpace.exp A} := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  let γ : ℝ → 𝔸 := fun α ↦ NormedSpace.exp (α • B) * NormedSpace.exp A
  have hcont : Continuous γ :=
    (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).mul continuous_const
  have himg : {M : 𝔸 | ∃ α ∈ Set.Icc (min 1 (Real.exp s)) (max 1 (Real.exp s)), M = γ α} =
      γ '' Set.Icc (min 1 (Real.exp s)) (max 1 (Real.exp s)) := by
    ext M; simp only [Set.mem_image, Set.mem_ofPred_eq, eq_comm]
  have hclosed : IsClosed
      {M : 𝔸 | ∃ α ∈ Set.Icc (min 1 (Real.exp s)) (max 1 (Real.exp s)), M = γ α} := by
    rw [himg]; exact (isCompact_Icc.image hcont).isClosed
  rw [productClosureSet_def]
  apply le_antisymm
  · refine closure_minimal ?_ hclosed
    intro M hM; rw [Set.mem_iUnion] at hM; rcases hM with ⟨⟨n, hn⟩, w, rfl⟩
    rw [wordExpProd_of_commutator_smul hs hn w]
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let S := Finset.univ.filter fun j : Fin (2 * n) ↦ w.letter j = .B
    have hbd (i : Fin (2 * n)) : Real.exp (s * ((prefixCountA w i.val : ℝ) / (n : ℝ))) ∈
        Set.Icc (min 1 (Real.exp s)) (max 1 (Real.exp s)) := by
      have hu0 : 0 ≤ (prefixCountA w i.val : ℝ) / (n : ℝ) := by positivity
      have hu1 : (prefixCountA w i.val : ℝ) / (n : ℝ) ≤ 1 :=
        (div_le_one hnpos).mpr (by exact_mod_cast prefixCountA_le w i.val)
      by_cases hs0 : 0 ≤ s
      · exact ⟨(min_le_left _ _).trans (Real.one_le_exp (mul_nonneg hs0 hu0)),
          (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_right _ _)⟩
      · have hs' : s ≤ 0 := le_of_not_ge hs0
        exact ⟨(min_le_right _ _).trans (Real.exp_le_exp.mpr (by nlinarith)),
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hs' hu0)).trans
            (le_max_left _ _)⟩
    have hsum_lo : (n : ℝ) * min 1 (Real.exp s) ≤
        ∑ i ∈ S, Real.exp (s * ((prefixCountA w i.val : ℝ) / (n : ℝ))) :=
      (by rw [Finset.sum_const, w.card_B, nsmul_eq_mul] :
        (n : ℝ) * min 1 (Real.exp s) = ∑ _ ∈ S, min 1 (Real.exp s)).trans_le
        (Finset.sum_le_sum fun i _ ↦ (hbd i).1)
    have hsum_hi : ∑ i ∈ S, Real.exp (s * ((prefixCountA w i.val : ℝ) / (n : ℝ))) ≤
        (n : ℝ) * max 1 (Real.exp s) :=
      (Finset.sum_le_sum fun i _ ↦ (hbd i).2).trans_eq
        (by rw [Finset.sum_const, w.card_B, nsmul_eq_mul])
    exact ⟨_, ⟨(by field_simp [hnpos.ne'] :
        min 1 (Real.exp s) = (1 / (n : ℝ)) * ((n : ℝ) * min 1 (Real.exp s))).trans_le
        (mul_le_mul_of_nonneg_left hsum_lo (by positivity)),
      (mul_le_mul_of_nonneg_left hsum_hi (by positivity)).trans_eq
        (by field_simp [hnpos.ne'])⟩, rfl⟩
  · rintro _ ⟨α, hα, rfl⟩
    obtain ⟨c, hc, hcexp⟩ : ∃ c ∈ Set.Icc (0 : ℝ) 1, Real.exp (s * c) = α := by
      by_cases hs0 : s = 0
      · subst hs0; simp only [Real.exp_zero, min_self, max_self, Set.Icc_self,
          Set.mem_singleton_iff] at hα; exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hα]⟩
      · have hαpos : 0 < α := lt_of_lt_of_le (lt_min zero_lt_one (Real.exp_pos s)) hα.1
        refine ⟨Real.log α / s, ?_, by rw [mul_div_cancel₀ _ hs0, Real.exp_log hαpos]⟩
        rcases lt_or_gt_of_ne hs0 with hlt | hgt
        · rw [min_eq_right (Real.exp_le_one_iff.mpr hlt.le),
            max_eq_left (Real.exp_le_one_iff.mpr hlt.le)] at hα
          exact ⟨div_nonneg_of_nonpos (Real.log_nonpos hαpos.le hα.2) hlt.le,
            (div_le_one_of_neg hlt).mpr ((Real.le_log_iff_exp_le hαpos).mpr hα.1)⟩
        · rw [min_eq_left (Real.one_le_exp hgt.le), max_eq_right (Real.one_le_exp hgt.le)] at hα
          exact ⟨div_nonneg (Real.log_nonneg hα.1) hgt.le,
            (div_le_one hgt).mpr ((Real.log_le_iff_le_exp hαpos).mpr hα.2)⟩
    let seq : ℕ → 𝔸 := fun n ↦ if hn : 0 < n then
      wordExpProd A B (blockWord2 (Nat.min_le_left n ⌊(n : ℝ) * c⌋₊)) else 1
    have hcoeff : Filter.Tendsto (fun n : ℕ ↦
        ((min n ⌊(n : ℝ) * c⌋₊ : ℕ) : ℝ) / (n : ℝ)) Filter.atTop (nhds c) := by
      have hdiv : Filter.Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) * c⌋₊ : ℝ) / (n : ℝ))
          Filter.atTop (nhds c) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (by simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_nhds_zero_nat :
            Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0)))
          tendsto_const_nhds ?_ ?_
        · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          have hlt := div_lt_div_of_pos_right (Nat.lt_floor_add_one ((n : ℝ) * c)) hnpos
          rw [mul_div_cancel_left₀ _ hnpos.ne', add_div, one_div] at hlt
          linarith
        · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          rw [div_le_iff₀ hnpos, mul_comm c (n : ℝ)]
          exact Nat.floor_le (mul_nonneg hnpos.le hc.1)
      refine hdiv.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hle : ⌊(n : ℝ) * c⌋₊ ≤ n := Nat.floor_le_of_le (by nlinarith [hc.2])
      simp [Nat.min_eq_right hle]
    have ht : Filter.Tendsto seq Filter.atTop (nhds (γ α)) := by
      have hlim := (hcont.tendsto (Real.exp (s * c))).comp
        ((Real.continuous_exp.tendsto (s * c)).comp ((tendsto_const_nhds (x := s)).mul hcoeff))
      dsimp only [Function.comp_def] at hlim
      rw [hcexp] at hlim
      refine hlim.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnpos : 0 < n := Nat.succ_le_iff.mp hn
      let w := blockWord2 (Nat.min_le_left n ⌊(n : ℝ) * c⌋₊)
      simp only [seq, hnpos, ↓reduceDIte]
      rw [wordExpProd_of_commutator_smul hs hnpos w]; dsimp [γ]; congr 2
      have hsum : ∑ i ∈ Finset.univ.filter (fun j : Fin (2 * n) ↦ w.letter j = .B),
          Real.exp (s * ((prefixCountA w i.val : ℝ) / (n : ℝ))) =
          (n : ℝ) * Real.exp (s * (((min n ⌊(n : ℝ) * c⌋₊ : ℕ) : ℝ) / (n : ℝ))) := by
        have hcon : ∀ i ∈ Finset.univ.filter (fun j : Fin (2 * n) ↦ w.letter j = .B),
            Real.exp (s * ((prefixCountA w i.val : ℝ) / (n : ℝ))) =
              Real.exp (s * (((min n ⌊(n : ℝ) * c⌋₊ : ℕ) : ℝ) / (n : ℝ))) := fun i hi ↦ by
          have hB := (mem_filter.mp hi).2
          have hj : min n ⌊(n : ℝ) * c⌋₊ ≤ i.val ∧ i.val < min n ⌊(n : ℝ) * c⌋₊ + n := by
            simp [w, blockWord2] at hB; omega
          rw [prefixCountA_blockWord2 (Nat.min_le_left n ⌊(n : ℝ) * c⌋₊) hj.1 hj.2]
        rw [Finset.sum_congr rfl hcon, Finset.sum_const, w.card_B, nsmul_eq_mul]
      rw [hsum, ← mul_assoc, one_div_mul_cancel (Nat.cast_pos.mpr hnpos).ne', one_mul]
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnpos : 0 < n := Nat.succ_le_iff.mp hn
    simp only [seq, hnpos, ↓reduceDIte]
    exact Set.mem_iUnion.mpr ⟨⟨n, hnpos⟩, Set.mem_range_self _⟩

private def flipWord2 {n : ℕ} (w : BalancedWord2 n) : BalancedWord2 n where
  letter i := (w.letter i).flip
  card_A := by
    have h : (Finset.univ.filter fun i : Fin (2 * n) ↦ (w.letter i).flip = .A) =
        Finset.univ.filter fun i : Fin (2 * n) ↦ w.letter i = .B := by
      ext i; rcases hlet : w.letter i with _ | _ <;> simp [hlet]
    rw [h, w.card_B]

private lemma flipWord2_flipWord2 {n : ℕ} (w : BalancedWord2 n) :
    flipWord2 (flipWord2 w) = w := by
  ext i; simp [flipWord2]

private lemma wordExpProd_flipWord2 {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] [Module ℝ 𝔸] (A B : 𝔸) {n : ℕ} (w : BalancedWord2 n) :
    wordExpProd A B w = wordExpProd B A (flipWord2 w) := by
  have hfn :
      (fun i : Fin (2 * n) ↦ NormedSpace.exp (((n : ℝ)⁻¹) • ((w.letter i).flip).select B A)) =
        fun i ↦ NormedSpace.exp (((n : ℝ)⁻¹) • (w.letter i).select A B) :=
    funext fun i ↦ by cases w.letter i <;> simp
  rw [wordExpProd_def, wordExpProd_def]; dsimp [flipWord2]; rw [hfn]

private lemma wordExpProd_add_commute_left {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {Z A₀ B : 𝔸} (hZA : Commute Z A₀) (hZB : Commute Z B) {n : ℕ}
    (hn : 0 < n) (w : BalancedWord2 n) :
    wordExpProd (Z + A₀) B w = NormedSpace.exp Z * wordExpProd A₀ B w := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let zN : 𝔸 := ((n : ℝ)⁻¹) • Z
  have hzA : Commute zN A₀ := hZA.smul_left _
  have hcomm_exp (C : 𝔸) (hZC : Commute Z C) (r : ℝ) :
      Commute (NormedSpace.exp (r • C)) (NormedSpace.exp zN) :=
    ((hZC.symm.smul_left r).smul_right _).exp_left.exp_right
  let L₁ := List.ofFn fun i : Fin (2 * n) ↦
    NormedSpace.exp (((n : ℝ)⁻¹) • (w.letter i).select (Z + A₀) B)
  let L₂ := List.ofFn fun i : Fin (2 * n) ↦
    NormedSpace.exp (((n : ℝ)⁻¹) • (w.letter i).select A₀ B)
  have hpref : ∀ j ≤ 2 * n, (L₁.take j).prod =
      NormedSpace.exp ((prefixCountA w j : ℝ) • zN) * (L₂.take j).prod := fun j hj ↦ by
    induction j with
    | zero => simp
    | succ k ih =>
      have hk : k < 2 * n := Nat.lt_of_succ_le hj
      rw [List.take_succ_eq_append_getElem (by simp [L₁, hk]), List.prod_append, List.prod_cons,
        List.prod_nil, mul_one, List.take_succ_eq_append_getElem (by simp [L₂, hk]),
        List.prod_append, List.prod_cons, List.prod_nil, mul_one, ih hk.le,
        (by simp [L₁] : L₁[k]'(by simp [L₁, hk]) =
          NormedSpace.exp (((n : ℝ)⁻¹) • (w.letter ⟨k, hk⟩).select (Z + A₀) B)),
        (by simp [L₂] : L₂[k]'(by simp [L₂, hk]) =
          NormedSpace.exp (((n : ℝ)⁻¹) • (w.letter ⟨k, hk⟩).select A₀ B)),
        prefixCountA_succ w hk]
      cases hlet : w.letter ⟨k, hk⟩
      · simp only [Letter2.select_A, ↓reduceIte, smul_add]
        rw [NormedSpace.exp_add_of_commute (hzA.smul_right _)]
        have hcomm_prod : Commute (L₂.take k).prod (NormedSpace.exp zN) := by
          refine Commute.list_prod_left _ _ fun x hx ↦ ?_
          obtain ⟨m, _, rfl⟩ := List.mem_ofFn.mp (List.take_subset _ _ hx)
          cases hm : w.letter m
          · simp only [Letter2.select_A]; exact hcomm_exp A₀ hZA _
          · simp only [Letter2.select_B]; exact hcomm_exp B hZB _
        have hexp_add :
            NormedSpace.exp ((prefixCountA w k : ℝ) • zN) * NormedSpace.exp zN =
              NormedSpace.exp (((prefixCountA w k + 1 : ℕ) : ℝ) • zN) := by
          conv_lhs => rhs; rw [← one_smul ℝ zN]
          rw [← NormedSpace.exp_add_of_commute ((Commute.refl zN).smul_left _ |>.smul_right _),
            ← add_smul]
          congr 2; push_cast; ring
        rw [mul_assoc (NormedSpace.exp _), ← mul_assoc (L₂.take k).prod, hcomm_prod.eq,
          ← mul_assoc (NormedSpace.exp _), ← mul_assoc (NormedSpace.exp _), hexp_add, mul_assoc]
      · simp only [Letter2.select_B, reduceCtorEq, ↓reduceIte, add_zero, mul_assoc]
  have hfull := hpref (2 * n) le_rfl
  rw [List.take_of_length_le (by simp [L₁]), List.take_of_length_le (by simp [L₂]),
    prefixCountA_two_mul] at hfull
  rw [wordExpProd_def, wordExpProd_def]
  change L₁.prod = NormedSpace.exp Z * L₂.prod
  rw [hfull]; congr 2; dsimp [zN]; rw [smul_smul, mul_inv_cancel₀ hnpos.ne', one_smul]

private lemma exp_smul_matE12_eval (α : ℝ) :
    NormedSpace.exp (α • matE12) = Matrix.of ![![(1 : ℂ), (α : ℂ)], ![0, 1]] := by
  open scoped Matrix.Norms.Operator in
  let +nondep : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := .restrictScalars ℚ ℝ _
  have hsq : matE12 ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, matE12_eq_of]
  have htsum : NormedSpace.exp (α • matE12) = 1 + α • matE12 := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    change (∑' k : ℕ, (Nat.factorial k : ℝ)⁻¹ • (α • matE12) ^ k) = 1 + α • matE12
    rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le'
        (by simp only [Finset.mem_range, not_lt] at hk; exact hk)
      rw [pow_add, (by rw [sq, smul_mul_smul_comm, ← sq matE12, hsq, smul_zero] :
        (α • matE12) ^ 2 = 0), mul_zero, smul_zero], Finset.sum_range_succ]
    simp
  rw [htsum]; ext i j; fin_cases i <;> fin_cases j <;> simp [matE12_eq_of, Complex.real_smul]

private lemma exp_complex_smul_matE12_eval (c : ℂ) :
    NormedSpace.exp (c • matE12) = Matrix.of ![![(1 : ℂ), c], ![0, 1]] := by
  open scoped Matrix.Norms.Operator in
  let +nondep : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := .restrictScalars ℚ ℂ _
  have hsq : matE12 ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, matE12_eq_of]
  have htsum : NormedSpace.exp (c • matE12) = 1 + c • matE12 := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    change (∑' k : ℕ, (Nat.factorial k : ℂ)⁻¹ • (c • matE12) ^ k) = 1 + c • matE12
    rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le'
        (by simp only [Finset.mem_range, not_lt] at hk; exact hk)
      rw [pow_add, (by rw [sq, smul_mul_smul_comm, ← sq matE12, hsq, smul_zero] :
        (c • matE12) ^ 2 = 0), mul_zero, smul_zero], Finset.sum_range_succ]
    simp
  rw [htsum]; ext i j; fin_cases i <;> fin_cases j <;> simp [matE12_eq_of]

/-- **Curve description for upper-triangular / diagonal pair when `a - b ∈ ℝ`
(`Revision3-arXiv.tex:805-808`)**: for `x a b : ℂ` and `r : ℝ` with `a - b = (r : ℂ)`,
with `A = Matrix.of ![![x, 1], ![0, x]]` and `B = Matrix.of ![![a, 0], ![0, b]]`, `\mathcal{S}` is
the compact one-dimensional segment
`{![![exp (x + a), α * exp (x + b)], ![0, exp (x + b)]] | α ∈ [min 1 (exp r), max 1 (exp r)]}`. -/
theorem productClosureSet_upperTriangular_diagonal_of_sub_real (x a b : ℂ) {r : ℝ}
    (hab : a - b = (r : ℂ)) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![x, 1], ![0, x]]
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![a, 0], ![0, b]]
    productClosureSet A B =
      {M : Matrix (Fin 2) (Fin 2) ℂ |
        ∃ α ∈ Set.Icc (min 1 (Real.exp r)) (max 1 (Real.exp r)),
          M = Matrix.of ![![Complex.exp (x + a), (α : ℂ) * Complex.exp (x + b)],
            ![0, Complex.exp (x + b)]]} := by
  intro A B
  let Z : Matrix (Fin 2) (Fin 2) ℂ := x • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hA_eq : A = Z + matE12 := (commutator_upperTriangular_diagonal x a b).1
  have hZA : Commute Z matE12 := (Commute.one_left matE12).smul_left x
  have hZB : Commute Z B := (Commute.one_left B).smul_left x
  have hs : B * matE12 - matE12 * B = r • matE12 := by
    refine (commutator_upperTriangular_diagonal x a b).2.2.trans ?_
    rw [hab]; ext i j; simp [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  have hmul_inv : NormedSpace.exp Z * NormedSpace.exp (-Z) = 1 := Matrix.exp_mul_exp_neg Z
  have hinv_mul : NormedSpace.exp (-Z) * NormedSpace.exp Z = 1 := Matrix.exp_neg_mul_exp Z
  let hHomeo : Matrix (Fin 2) (Fin 2) ℂ ≃ₜ Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun M ↦ NormedSpace.exp Z * M
      invFun := fun M ↦ NormedSpace.exp (-Z) * M
      left_inv := fun M ↦ by dsimp only; rw [← mul_assoc, hinv_mul, one_mul]
      right_inv := fun M ↦ by dsimp only; rw [← mul_assoc, hmul_inv, one_mul]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hHomeo_apply (M : Matrix (Fin 2) (Fin 2) ℂ) : hHomeo M = NormedSpace.exp Z * M := rfl
  have hword_eq : ∀ {n : ℕ} (hn : 0 < n) (w : BalancedWord2 n),
      wordExpProd A B w = hHomeo (wordExpProd B matE12 (flipWord2 w)) := by
    intro n hn w
    have hstep : wordExpProd (Z + matE12) B w = NormedSpace.exp Z * wordExpProd matE12 B w := by
      open scoped Matrix.Norms.Operator in
      exact wordExpProd_add_commute_left hZA hZB hn w
    rw [hHomeo_apply, hA_eq, hstep, wordExpProd_flipWord2]
  have hU_eq : (⋃ n : {k : ℕ // 0 < k}, Set.range (wordExpProd A B (n := n.1))) =
      hHomeo '' (⋃ n : {k : ℕ // 0 < k}, Set.range (wordExpProd B matE12 (n := n.1))) := by
    ext M; simp only [Set.mem_iUnion, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨⟨n, hn⟩, w, rfl⟩
      exact ⟨wordExpProd B matE12 (flipWord2 w), ⟨⟨n, hn⟩, flipWord2 w, rfl⟩,
        (hword_eq hn w).symm⟩
    · rintro ⟨_, ⟨⟨n, hn⟩, w, rfl⟩, rfl⟩
      refine ⟨⟨n, hn⟩, flipWord2 w, ?_⟩
      rw [hword_eq hn (flipWord2 w), flipWord2_flipWord2]
  have hS_eq : productClosureSet A B = hHomeo '' productClosureSet B matE12 := by
    rw [productClosureSet_def, productClosureSet_def, hU_eq, hHomeo.image_closure]
  have hS_Bm : productClosureSet B matE12 =
      {M : Matrix (Fin 2) (Fin 2) ℂ |
        ∃ α ∈ Set.Icc (min 1 (Real.exp r)) (max 1 (Real.exp r)),
          M = NormedSpace.exp (α • matE12) * NormedSpace.exp B} := by
    open scoped Matrix.Norms.Operator in
    exact productClosureSet_of_commutator_smul hs
  have hexpZ : NormedSpace.exp Z = Matrix.of ![![Complex.exp x, 0], ![0, Complex.exp x]] := by
    have hz_diag : Z = Matrix.diagonal ![x, x] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Z]
    rw [hz_diag, Matrix.exp_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [← Complex.exp_eq_exp_ℂ]
  have hexpB : NormedSpace.exp B = Matrix.of ![![Complex.exp a, 0], ![0, Complex.exp b]] := by
    have hB_diag : B = Matrix.diagonal ![a, b] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B]
    rw [hB_diag, Matrix.exp_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [← Complex.exp_eq_exp_ℂ]
  rw [hS_eq, hS_Bm]
  ext M; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨N, ⟨α, hα, rfl⟩, rfl⟩
    refine ⟨α, hα, ?_⟩
    rw [hHomeo_apply, hexpZ, exp_smul_matE12_eval, hexpB]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.exp_add]; ring
  · rintro ⟨α, hα, rfl⟩
    refine ⟨NormedSpace.exp (α • matE12) * NormedSpace.exp B, ⟨α, hα, rfl⟩, ?_⟩
    rw [hHomeo_apply, hexpZ, exp_smul_matE12_eval, hexpB]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.exp_add]; ring

/-- **Curve description for upper-triangular / diagonal pair (`Revision3-arXiv.tex:805-808`)**:
for `x : ℂ` and `a b : ℝ`, with `A = Matrix.of ![![x, 1], ![0, x]]` and
`B = Matrix.of ![![a, 0], ![0, b]]`, `\mathcal{S}` is the compact one-dimensional segment
`{![![exp (x + a), α * exp (x + b)], ![0, exp (x + b)]] |`
`α ∈ [min 1 (exp (a - b)), max 1 (exp (a - b))]}`. -/
theorem productClosureSet_upperTriangular_diagonal (x : ℂ) (a b : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![x, 1], ![0, x]]
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(a : ℂ), 0], ![0, (b : ℂ)]]
    productClosureSet A B =
      {M : Matrix (Fin 2) (Fin 2) ℂ |
        ∃ α ∈ Set.Icc (min 1 (Real.exp (a - b))) (max 1 (Real.exp (a - b))),
          M = Matrix.of ![![Complex.exp (x + a), (α : ℂ) * Complex.exp (x + b)],
            ![0, Complex.exp (x + b)]]} := by
  simpa [Complex.ofReal_sub] using
    productClosureSet_upperTriangular_diagonal_of_sub_real x (a : ℂ) (b : ℂ) (r := a - b)
      (by simp)

/-- Endpoint check for `productClosureSet_upperTriangular_diagonal`:
for `x : ℂ` and `a b : ℝ`, both `exp A * exp B` (`α = 1`) and `exp B * exp A`
(`α = Real.exp (a - b)`) lie on the parameterized curve. -/
theorem productClosureSet_upperTriangular_diagonal_endpoints (x : ℂ) (a b : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![x, 1], ![0, x]]
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(a : ℂ), 0], ![0, (b : ℂ)]]
    (NormedSpace.exp A * NormedSpace.exp B =
        Matrix.of ![![Complex.exp (x + a), (1 : ℂ) * Complex.exp (x + b)],
          ![0, Complex.exp (x + b)]] ∧
      NormedSpace.exp B * NormedSpace.exp A =
        Matrix.of ![![Complex.exp (x + a), (Real.exp (a - b) : ℂ) * Complex.exp (x + b)],
          ![0, Complex.exp (x + b)]]) ∧
      NormedSpace.exp A * NormedSpace.exp B ∈ productClosureSet A B ∧
      NormedSpace.exp B * NormedSpace.exp A ∈ productClosureSet A B := by
  intro A B
  have h1 :
      NormedSpace.exp A = Matrix.of ![![Complex.exp x, Complex.exp x], ![0, Complex.exp x]] := by
    have hA_eq : A = x • (1 : Matrix (Fin 2) (Fin 2) ℂ) + matE12 :=
      (commutator_upperTriangular_diagonal x a b).1
    have hcomm : Commute (x • (1 : Matrix (Fin 2) (Fin 2) ℂ)) matE12 :=
      (Commute.one_left matE12).smul_left x
    have hexpZ : NormedSpace.exp (x • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        Matrix.of ![![Complex.exp x, 0], ![0, Complex.exp x]] := by
      have hz : x • (1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![x, x] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hz, Matrix.exp_diagonal]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [← Complex.exp_eq_exp_ℂ]
    rw [hA_eq, Matrix.exp_add_of_commute _ _ hcomm, hexpZ,
      (by simpa using exp_smul_matE12_eval 1 :
        NormedSpace.exp matE12 = Matrix.of ![![(1 : ℂ), (1 : ℂ)], ![0, 1]])]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : NormedSpace.exp B = Matrix.of ![![Complex.exp a, 0], ![0, Complex.exp b]] := by
    have hB_diag : B = Matrix.diagonal ![(a : ℂ), (b : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B]
    rw [hB_diag, Matrix.exp_diagonal]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [← Complex.exp_eq_exp_ℂ]
  have hAB : NormedSpace.exp A * NormedSpace.exp B =
      Matrix.of ![![Complex.exp (x + a), (1 : ℂ) * Complex.exp (x + b)],
        ![0, Complex.exp (x + b)]] := by
    rw [h1, h2]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_add]
  have hBA : NormedSpace.exp B * NormedSpace.exp A =
      Matrix.of ![![Complex.exp (x + a), (Real.exp (a - b) : ℂ) * Complex.exp (x + b)],
        ![0, Complex.exp (x + b)]] := by
    rw [h1, h2]; ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_mul, Matrix.vecMul_cons, Matrix.head_cons, Matrix.smul_cons, smul_eq_mul,
        Matrix.smul_empty, Matrix.tail_cons, zero_smul, Matrix.empty_vecMul, add_zero, mul_zero,
        zero_add, Matrix.empty_mul, Equiv.symm_apply_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_exp,
        Complex.ofReal_sub]
    · rw [← Complex.exp_add, add_comm]
    · rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    · rw [← Complex.exp_add, add_comm]
  have hset := productClosureSet_upperTriangular_diagonal x a b
  dsimp only at hset
  refine ⟨⟨hAB, hBA⟩, ?_, ?_⟩
  · rw [hset]; exact ⟨1, ⟨min_le_left _ _, le_max_left _ _⟩, hAB⟩
  · rw [hset]; exact ⟨Real.exp (a - b), ⟨min_le_right _ _, le_max_right _ _⟩, hBA⟩

private def localABAB : BalancedWord2 2 where
  letter i := if i.val = 0 ∨ i.val = 2 then .A else .B
  card_A := by decide

private def localABBA : BalancedWord2 2 where
  letter i := if i.val = 0 ∨ i.val = 3 then .A else .B
  card_A := by decide

private def wordABBBBAAA : BalancedWord2 4 where
  letter i := if i.val = 0 ∨ 5 ≤ i.val then .A else .B
  card_A := by decide

private lemma not_three_mem_real_affine_line {S : Set (Matrix (Fin 2) (Fin 2) ℂ)}
    {M₁ M₂ M₃ : Matrix (Fin 2) (Fin 2) ℂ} (h₁ : M₁ ∈ S) (h₂ : M₂ ∈ S) (h₃ : M₃ ∈ S)
    (him₁ : (M₁ 0 1).im = 0) (him₂ : (M₂ 0 1).im = 0) (him₃ : (M₃ 0 1).im = 1)
    (hne : M₁ 0 1 ≠ M₂ 0 1) :
    ∀ M₀ V : Matrix (Fin 2) (Fin 2) ℂ, ¬ (S ⊆ {M | ∃ t : ℝ, M = M₀ + t • V}) := by
  rintro M₀ V hsub
  obtain ⟨t₁, ht₁⟩ := hsub h₁
  obtain ⟨t₂, ht₂⟩ := hsub h₂
  obtain ⟨t₃, ht₃⟩ := hsub h₃
  have htne : t₁ ≠ t₂ := fun h ↦ hne (by rw [ht₁, ht₂, h])
  have he1 : (M₁ 0 1).im = (M₀ 0 1).im + t₁ * (V 0 1).im := by simp [ht₁, Complex.real_smul]
  have he2 : (M₂ 0 1).im = (M₀ 0 1).im + t₂ * (V 0 1).im := by simp [ht₂, Complex.real_smul]
  have he3 : (M₃ 0 1).im = (M₀ 0 1).im + t₃ * (V 0 1).im := by simp [ht₃, Complex.real_smul]
  have hmul : (t₁ - t₂) * (V 0 1).im = 0 := by linarith
  have hv_im : (V 0 1).im = 0 := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr htne)
  rw [hv_im, mul_zero, add_zero] at he1 he3
  linarith

private lemma wordExpProd_diagTwoPiI_matE12 :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2 * Real.pi * Complex.I, 0], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℂ := matE12
    A * B - B * A = (2 * Real.pi * Complex.I) • B ∧
      NormedSpace.exp A = 1 ∧
      NormedSpace.exp A * NormedSpace.exp B = Matrix.of ![![(1 : ℂ), 1], ![0, 1]] ∧
      NormedSpace.exp B * NormedSpace.exp A = Matrix.of ![![(1 : ℂ), 1], ![0, 1]] ∧
      wordExpProd A B (stdWord2 1) = Matrix.of ![![(1 : ℂ), 1], ![0, 1]] ∧
      wordExpProd A B localABAB = 1 ∧
      wordExpProd A B localABBA = Matrix.of ![![(1 : ℂ), -1], ![0, 1]] ∧
      wordExpProd A B wordABBBBAAA = Matrix.of ![![(1 : ℂ), Complex.I], ![0, 1]] := by
  intro A B
  have hs : A * B - B * A = (2 * Real.pi * Complex.I) • B := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, matE12_eq_of]
  have hexpA : NormedSpace.exp A = 1 := by
    have hAd : A = Matrix.diagonal ![2 * Real.pi * Complex.I, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    rw [hAd, Matrix.exp_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [← Complex.exp_eq_exp_ℂ, Complex.exp_two_pi_mul_I]
  have hexpB : NormedSpace.exp B = Matrix.of ![![(1 : ℂ), 1], ![0, 1]] := by
    simpa using exp_smul_matE12_eval 1
  have hword {n : ℕ} (hn : 0 < n) (w : BalancedWord2 n) :
      wordExpProd A B w = NormedSpace.exp
        (((1 / (n : ℂ)) * ∑ i ∈ Finset.univ.filter (fun j : Fin (2 * n) ↦ w.letter j = .B),
          Complex.exp ((2 * Real.pi * Complex.I) *
            ((prefixCountA w i.val : ℂ) / (n : ℂ)))) • B) * NormedSpace.exp A := by
    open scoped Matrix.Norms.Operator in
    exact wordExpProd_of_commutator_smul_complex hs hn w
  refine ⟨hs, hexpA, by rw [hexpA, one_mul, hexpB], by rw [hexpA, mul_one, hexpB], ?_, ?_, ?_, ?_⟩
  · rw [wordExpProd_stdWord2]; simp [hexpA, hexpB]
  · rw [hword (by decide) localABAB, hexpA, mul_one]
    have hsum : (1 / (2 : ℂ)) *
        ∑ i ∈ Finset.univ.filter (fun j : Fin (2 * 2) ↦ localABAB.letter j = .B),
          Complex.exp ((2 * Real.pi * Complex.I) *
            ((prefixCountA localABAB i.val : ℂ) / (2 : ℂ))) = 0 := by
      have hp1 : prefixCountA localABAB 1 = 1 := by rw [prefixCountA_def]; decide
      have hp3 : prefixCountA localABAB 3 = 2 := by rw [prefixCountA_def]; decide
      rw [Finset.sum_filter, Fin.sum_univ_four]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
        hp1, hp3, Nat.cast_one, Nat.cast_ofNat]
      simp only [localABAB, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl]
      norm_num
      rw [show (2 * (Real.pi : ℂ) * Complex.I) * (1 / 2) = Real.pi * Complex.I by ring,
        Complex.exp_pi_mul_I]
      ring
    simp only [Nat.cast_ofNat]
    rw [hsum, zero_smul, NormedSpace.exp_zero]
  · rw [hword (by decide) localABBA, hexpA, mul_one]
    have hsum : (1 / (2 : ℂ)) *
        ∑ i ∈ Finset.univ.filter (fun j : Fin (2 * 2) ↦ localABBA.letter j = .B),
          Complex.exp ((2 * Real.pi * Complex.I) *
            ((prefixCountA localABBA i.val : ℂ) / (2 : ℂ))) = (-1 : ℂ) := by
      have hp1 : prefixCountA localABBA 1 = 1 := by rw [prefixCountA_def]; decide
      have hp2 : prefixCountA localABBA 2 = 1 := by rw [prefixCountA_def]; decide
      rw [Finset.sum_filter, Fin.sum_univ_four]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
        hp1, hp2, Nat.cast_one]
      simp only [localABBA, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl]
      norm_num
      rw [show (2 * (Real.pi : ℂ) * Complex.I) * (1 / 2) = Real.pi * Complex.I by ring,
        Complex.exp_pi_mul_I]
      ring
    simp only [Nat.cast_ofNat]
    rw [hsum, exp_complex_smul_matE12_eval]
  · rw [hword (by decide) wordABBBBAAA, hexpA, mul_one]
    have hsum : (1 / (4 : ℂ)) *
        ∑ i ∈ Finset.univ.filter (fun j : Fin (2 * 4) ↦ wordABBBBAAA.letter j = .B),
          Complex.exp ((2 * Real.pi * Complex.I) *
            ((prefixCountA wordABBBBAAA i.val : ℂ) / (4 : ℂ))) = Complex.I := by
      have hp1 : prefixCountA wordABBBBAAA 1 = 1 := by rw [prefixCountA_def]; decide
      have hp2 : prefixCountA wordABBBBAAA 2 = 1 := by rw [prefixCountA_def]; decide
      have hp3 : prefixCountA wordABBBBAAA 3 = 1 := by rw [prefixCountA_def]; decide
      have hp4 : prefixCountA wordABBBBAAA 4 = 1 := by rw [prefixCountA_def]; decide
      rw [Finset.sum_filter, Fin.sum_univ_eight]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
        show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
        show (7 : Fin 8).val = 7 from rfl, hp1, hp2, hp3, hp4, Nat.cast_one]
      simp only [wordABBBBAAA, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
        show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
        show (7 : Fin 8).val = 7 from rfl]
      norm_num
      rw [show (2 * (Real.pi : ℂ) * Complex.I) * (1 / 4) = Real.pi / 2 * Complex.I by ring,
        Complex.exp_pi_div_two_mul_I]
      ring
    simp only [Nat.cast_ofNat]
    rw [hsum, exp_complex_smul_matE12_eval]

/-- **Erratum counterexample for `Revision3-arXiv.tex:803` over `ℂ`**:
when `A = Matrix.of ![![2πi, 0], ![0, 0]]` and `B = E₁₂` in `M₂(ℂ)`, `[A, B] = (2πi) • B`
(`s = 2πi ∉ ℝ`). Although `exp A * exp B = exp B * exp A = ![![1, 1], ![0, 1]]`,
`productClosureSet A B` contains `1`, `![![1, -1], ![0, 1]]`, and `![![1, I], ![0, 1]]`, so it
neither coincides with `{exp (α • B) * exp A | α : ℝ}` nor lies in any one-dimensional real
affine line. -/
theorem erratum_remark_commutator_smul_complex_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2 * Real.pi * Complex.I, 0], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℂ := matE12
    A * B - B * A = (2 * Real.pi * Complex.I) • B ∧
      NormedSpace.exp A * NormedSpace.exp B = NormedSpace.exp B * NormedSpace.exp A ∧
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ productClosureSet A B ∧
      Matrix.of ![![(1 : ℂ), -1], ![0, 1]] ∈ productClosureSet A B ∧
      Matrix.of ![![(1 : ℂ), Complex.I], ![0, 1]] ∈ productClosureSet A B ∧
      Matrix.of ![![(1 : ℂ), Complex.I], ![0, 1]] ∉
        {M : Matrix (Fin 2) (Fin 2) ℂ |
          ∃ α : ℝ, M = NormedSpace.exp (α • B) * NormedSpace.exp A} ∧
      ∀ M₀ V : Matrix (Fin 2) (Fin 2) ℂ,
        ¬ (productClosureSet A B ⊆ {M | ∃ t : ℝ, M = M₀ + t • V}) := by
  intro A B
  obtain ⟨hs, hexpA, _, _, hstd, hABAB, hABBA, hABBBBAAA⟩ := wordExpProd_diagTwoPiI_matE12
  have h1_mem : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ productClosureSet A B :=
    hABAB ▸ wordExpProd_mem_productClosureSet A B (by decide) localABAB
  have hm1_mem : Matrix.of ![![(1 : ℂ), -1], ![0, 1]] ∈ productClosureSet A B :=
    hABBA ▸ wordExpProd_mem_productClosureSet A B (by decide) localABBA
  have hI_mem : Matrix.of ![![(1 : ℂ), Complex.I], ![0, 1]] ∈ productClosureSet A B :=
    hABBBBAAA ▸ wordExpProd_mem_productClosureSet A B (by decide) wordABBBBAAA
  have hp1_mem : Matrix.of ![![(1 : ℂ), 1], ![0, 1]] ∈ productClosureSet A B :=
    hstd ▸ wordExpProd_mem_productClosureSet A B (by decide) (stdWord2 1)
  have hnot_real : Matrix.of ![![(1 : ℂ), Complex.I], ![0, 1]] ∉
      {M : Matrix (Fin 2) (Fin 2) ℂ |
        ∃ α : ℝ, M = NormedSpace.exp (α • B) * NormedSpace.exp A} := by
    rintro ⟨α, hα⟩
    rw [exp_smul_matE12_eval, hexpA, mul_one] at hα
    have h01 : Complex.I = (α : ℂ) := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hα
    exact absurd (congrArg Complex.im h01) (by norm_num)
  have hnot_line := not_three_mem_real_affine_line h1_mem hp1_mem hI_mem
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hs, by rw [wordExpProd_diagTwoPiI_matE12.2.2.1, wordExpProd_diagTwoPiI_matE12.2.2.2.1],
    h1_mem, hm1_mem, hI_mem, hnot_real, hnot_line⟩

/-- **Distinct-endpoint complex counterexample for `Revision3-arXiv.tex:803`**:
for `A = Matrix.of ![![πi, 0], ![0, 0]]` and `B = E₁₂`, `[A, B] = (πi) • B` and
`exp A * exp B ≠ exp B * exp A`, yet `wordExpProd A B wordABBA = ![![-1, I], ![0, 1]]` lies in
`productClosureSet A B`, outside `{exp (α • B) * exp A | α : ℝ}` and outside any real affine line.
-/
theorem erratum_remark_commutator_smul_complex_distinct_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![Real.pi * Complex.I, 0], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℂ := matE12
    A * B - B * A = (Real.pi * Complex.I) • B ∧
      NormedSpace.exp A * NormedSpace.exp B ≠ NormedSpace.exp B * NormedSpace.exp A ∧
      Matrix.of ![![(-1 : ℂ), Complex.I], ![0, 1]] ∈ productClosureSet A B ∧
      Matrix.of ![![(-1 : ℂ), Complex.I], ![0, 1]] ∉
        {M : Matrix (Fin 2) (Fin 2) ℂ |
          ∃ α : ℝ, M = NormedSpace.exp (α • B) * NormedSpace.exp A} ∧
      ∀ M₀ V : Matrix (Fin 2) (Fin 2) ℂ,
        ¬ (productClosureSet A B ⊆ {M | ∃ t : ℝ, M = M₀ + t • V}) := by
  intro A B
  have hs : A * B - B * A = (Real.pi * Complex.I) • B := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, matE12_eq_of]
  have hexpA : NormedSpace.exp A = Matrix.of ![![(-1 : ℂ), 0], ![0, 1]] := by
    have hAd : A = Matrix.diagonal ![Real.pi * Complex.I, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    rw [hAd, Matrix.exp_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [← Complex.exp_eq_exp_ℂ, Complex.exp_pi_mul_I]
  have hexpB : NormedSpace.exp B = Matrix.of ![![(1 : ℂ), 1], ![0, 1]] := by
    simpa using exp_smul_matE12_eval 1
  have hAB_val : NormedSpace.exp A * NormedSpace.exp B = Matrix.of ![![(-1 : ℂ), -1], ![0, 1]] := by
    rw [hexpA, hexpB]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hBA_val : NormedSpace.exp B * NormedSpace.exp A = Matrix.of ![![(-1 : ℂ), 1], ![0, 1]] := by
    rw [hexpA, hexpB]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hne : NormedSpace.exp A * NormedSpace.exp B ≠ NormedSpace.exp B * NormedSpace.exp A := by
    intro h; have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
    rw [hAB_val, hBA_val] at h01; norm_num at h01
  have hAB_mem : Matrix.of ![![(-1 : ℂ), -1], ![0, 1]] ∈ productClosureSet A B := by
    have hw : wordExpProd A B (stdWord2 1) = Matrix.of ![![(-1 : ℂ), -1], ![0, 1]] := by
      rw [wordExpProd_stdWord2]; simpa using hAB_val
    exact hw ▸ wordExpProd_mem_productClosureSet A B (by decide) (stdWord2 1)
  have hBA_mem : Matrix.of ![![(-1 : ℂ), 1], ![0, 1]] ∈ productClosureSet A B := by
    have hw : wordExpProd A B (flipWord2 (stdWord2 1)) =
        Matrix.of ![![(-1 : ℂ), 1], ![0, 1]] := by
      rw [wordExpProd_flipWord2, flipWord2_flipWord2]
      exact (wordExpProd_stdWord2 B A 1).trans (by simpa using hBA_val)
    exact hw ▸ wordExpProd_mem_productClosureSet A B (by decide) (flipWord2 (stdWord2 1))
  have hABBA_val : wordExpProd A B localABBA = Matrix.of ![![(-1 : ℂ), Complex.I], ![0, 1]] := by
    have hword : wordExpProd A B localABBA = NormedSpace.exp
        (((1 / (2 : ℂ)) *
          ∑ i ∈ Finset.univ.filter (fun j : Fin (2 * 2) ↦ localABBA.letter j = .B),
            Complex.exp ((Real.pi * Complex.I) *
              ((prefixCountA localABBA i.val : ℂ) / (2 : ℂ)))) • B) * NormedSpace.exp A := by
      open scoped Matrix.Norms.Operator in
      exact wordExpProd_of_commutator_smul_complex hs (by decide) localABBA
    have hsum : (1 / (2 : ℂ)) *
        ∑ i ∈ Finset.univ.filter (fun j : Fin (2 * 2) ↦ localABBA.letter j = .B),
          Complex.exp ((Real.pi * Complex.I) * ((prefixCountA localABBA i.val : ℂ) / (2 : ℂ))) =
        Complex.I := by
      have hp1 : prefixCountA localABBA 1 = 1 := by rw [prefixCountA_def]; decide
      have hp2 : prefixCountA localABBA 2 = 1 := by rw [prefixCountA_def]; decide
      rw [Finset.sum_filter, Fin.sum_univ_four]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
        hp1, hp2, Nat.cast_one]
      simp only [localABBA, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl]
      norm_num
      rw [show (Real.pi * Complex.I) * (1 / 2) = Real.pi / 2 * Complex.I by ring,
        Complex.exp_pi_div_two_mul_I]
      ring
    rw [hword, hsum, exp_complex_smul_matE12_eval, hexpA]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hI_mem : Matrix.of ![![(-1 : ℂ), Complex.I], ![0, 1]] ∈ productClosureSet A B :=
    hABBA_val ▸ wordExpProd_mem_productClosureSet A B (by decide) localABBA
  have hnot_real : Matrix.of ![![(-1 : ℂ), Complex.I], ![0, 1]] ∉
      {M : Matrix (Fin 2) (Fin 2) ℂ |
        ∃ α : ℝ, M = NormedSpace.exp (α • B) * NormedSpace.exp A} := by
    rintro ⟨α, hα⟩
    rw [exp_smul_matE12_eval, hexpA] at hα
    have h01 : Complex.I = (α : ℂ) := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hα
    exact absurd (congrArg Complex.im h01) (by norm_num)
  have hnot_line := not_three_mem_real_affine_line hAB_mem hBA_mem hI_mem
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hs, hne, hI_mem, hnot_real, hnot_line⟩

/-- **Erratum counterexample for `Revision3-arXiv.tex:805-808` over `ℂ`**:
for `x = 0`, `a = 2πi`, `b = 0` (`a ≠ b` in `ℂ`), `A = ![![0, 1], ![0, 0]]` and
`B = ![![2πi, 0], ![0, 0]]` satisfy `exp A * exp B = exp B * exp A = ![![1, 1], ![0, 1]]`, yet
`1`, `![![1, -1], ![0, 1]]`, and `![![1, I], ![0, 1]]` all lie in `productClosureSet A B`,
refuting both the real-parameter curve and containment in any one-dimensional real affine line. -/
theorem erratum_remark_upperTriangular_diagonal_complex_counterexample :
    let x : ℂ := 0
    let a : ℂ := 2 * Real.pi * Complex.I
    let b : ℂ := 0
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![x, 1], ![0, x]]
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![a, 0], ![0, b]]
    a ≠ b ∧
      NormedSpace.exp A * NormedSpace.exp B = NormedSpace.exp B * NormedSpace.exp A ∧
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ productClosureSet A B ∧
      Matrix.of ![![(1 : ℂ), -1], ![0, 1]] ∈ productClosureSet A B ∧
      Matrix.of ![![(1 : ℂ), Complex.I], ![0, 1]] ∈ productClosureSet A B ∧
      Matrix.of ![![(1 : ℂ), Complex.I], ![0, 1]] ∉
        {M : Matrix (Fin 2) (Fin 2) ℂ |
          ∃ α : ℝ, M = Matrix.of ![![Complex.exp (x + a), (α : ℂ) * Complex.exp (x + b)],
            ![0, Complex.exp (x + b)]]} ∧
      ∀ M₀ V : Matrix (Fin 2) (Fin 2) ℂ,
        ¬ (productClosureSet A B ⊆ {M | ∃ t : ℝ, M = M₀ + t • V}) := by
  intro x a b A B
  have hab : a ≠ b := by
    intro h; have him := congrArg Complex.im h; simp [a, b] at him
  have hA_eq : A = matE12 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, x, matE12_eq_of]
  have hB_eq : B = Matrix.of ![![2 * Real.pi * Complex.I, 0], ![0, 0]] := rfl
  obtain ⟨_, _, hexp1, hexp2, hstd, hABAB, hABBA, hABBBBAAA⟩ := wordExpProd_diagTwoPiI_matE12
  rw [← hB_eq, ← hA_eq] at hexp1 hexp2 hstd hABAB hABBA hABBBBAAA
  rw [wordExpProd_flipWord2] at hstd hABAB hABBA hABBBBAAA
  have h1_mem : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ productClosureSet A B :=
    hABAB ▸ wordExpProd_mem_productClosureSet A B (by decide) (flipWord2 localABAB)
  have hm1_mem : Matrix.of ![![(1 : ℂ), -1], ![0, 1]] ∈ productClosureSet A B :=
    hABBA ▸ wordExpProd_mem_productClosureSet A B (by decide) (flipWord2 localABBA)
  have hI_mem : Matrix.of ![![(1 : ℂ), Complex.I], ![0, 1]] ∈ productClosureSet A B :=
    hABBBBAAA ▸ wordExpProd_mem_productClosureSet A B (by decide) (flipWord2 wordABBBBAAA)
  have hp1_mem : Matrix.of ![![(1 : ℂ), 1], ![0, 1]] ∈ productClosureSet A B :=
    hstd ▸ wordExpProd_mem_productClosureSet A B (by decide) (flipWord2 (stdWord2 1))
  have hnot_real : Matrix.of ![![(1 : ℂ), Complex.I], ![0, 1]] ∉
      {M : Matrix (Fin 2) (Fin 2) ℂ |
        ∃ α : ℝ, M = Matrix.of ![![Complex.exp (x + a), (α : ℂ) * Complex.exp (x + b)],
          ![0, Complex.exp (x + b)]]} := by
    rintro ⟨α, hα⟩
    have h01 : Complex.I = (α : ℂ) := by
      simpa [x, b] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hα
    exact absurd (congrArg Complex.im h01) (by norm_num)
  have hnot_line := not_three_mem_real_affine_line h1_mem hp1_mem hI_mem
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hab, by rw [hexp1, hexp2], h1_mem, hm1_mem, hI_mem, hnot_real, hnot_line⟩

end CommutatorCurves

end Papers.arxiv_2207_00613
