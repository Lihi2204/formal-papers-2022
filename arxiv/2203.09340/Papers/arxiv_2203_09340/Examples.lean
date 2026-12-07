module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nathan Fox, "Connecting Slow Solutions to
Nested Recurrences with Linear Recurrent Sequences", arXiv:2203.09340 (v2),
https://arxiv.org/abs/2203.09340. Original paper copyright (c) 2022 Nathan Fox, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2203_09340.Asymptotics
public import Papers.arxiv_2203_09340.PlaceValue

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Illustrative Examples and Appendix A Errata

Lean 4 formalization of Appendix A (`\section{Some Examples}`,
`TreeStuff.tex`, lines 1483–1608, together with `fib_example.tex`, `other_example2.tex`, and
`other_example_t0.tex`–`other_example_t6.tex`) of Nathan Fox, *Connecting Slow Solutions to Nested
Recurrences with Linear Recurrent Sequences* (`arXiv:2203.09340v2`), under standard Lean axioms.

## Main declarations

* Section 1 (`a_n = λ * a_{n-1}`, `λ ≥ 2`): `constMul_seq`, `constMul_finiteTree_spec`,
  `constMul_skeleton_children_length`, `isPlaceValueRep_constMul`, `constMul_base_lam_rep`,
  `constMul_seqFreq_pow`, `constMul_seqFreq`, `specDomRoot_constMul`,
  `constMul_leafCount_div_tendsto`, `genConolly_div_tendsto`, `conollySeq_div_tendsto`,
  `tannySeq_div_tendsto`.
* Section 2 (Fibonacci `a_n = a_{n-1} + a_{n-2}`): `fib_seq`, `fib_seq_neg_one`,
  `fib_finiteTree_numLeaves`, `fib_skeleton_child_counts`, `fib_example_tree_checks`,
  `fib_zeckendorf_rep`, `fib_seqFreq_eq`, `fib_seqFreq_fib`, `fibNestedRhs`, `leafCount_fib_rec`,
  `erratum_fibNestedRec_counterexample`, `specDomRoot_fib`, `fib_leafCount_div_tendsto`,
  `fib_limit_approx`.
* Section 3 (`a_n = a_{n-1} + 2 a_{n-2} + 3 a_{n-4}`): `ex1203_finiteTree_counts`,
  `ex1203_isAZeckWord_digit_rules`, `ex1203_not_placeValue`, `ex1203_seqFreq_eq`,
  `ex1203NestedRhs`, `leafCount_ex1203_rec`, `leafCount_ex1203_zero_rec`,
  `erratum_ex1203NestedRec_counterexample`, `specCharPolyReal_ex1203`,
  `specDomRoot_ex1203_bounds`, `ex1203_leafCount_div_tendsto`, `ex1203_limit_approx`.

## Source correspondence

* Appendix A.1 (`TreeStuff.tex`, lines 1486–1500): `constMul_seq`, `constMul_finiteTree_spec`,
  `constMul_skeleton_children_length`, `isPlaceValueRep_constMul`, `constMul_base_lam_rep`,
  `constMul_seqFreq_pow`, `constMul_seqFreq`, `specDomRoot_constMul`,
  `constMul_leafCount_div_tendsto`, `genConolly_div_tendsto`, `conollySeq_div_tendsto`,
  `tannySeq_div_tendsto`.
* Appendix A.2 (`TreeStuff.tex`, lines 1501–1529, `fib_example.tex`): `fib_seq`,
  `fib_seq_neg_one`, `fib_finiteTree_numLeaves`, `fib_skeleton_child_counts`,
  `fib_example_tree_checks`, `fib_zeckendorf_rep`, `fib_seqFreq_eq`, `fib_seqFreq_fib`,
  `fibNestedRhs`, `leafCount_fib_rec`, `specDomRoot_fib`, `fib_leafCount_div_tendsto`,
  `fib_limit_approx`.
* Appendix A.3 (`TreeStuff.tex`, lines 1531–1608, `other_example2.tex`,
  `other_example_t0.tex`–`other_example_t6.tex`): `ex1203_finiteTree_counts`,
  `ex1203_isAZeckWord_digit_rules`, `ex1203_not_placeValue`, `ex1203_seqFreq_eq`,
  `ex1203NestedRhs`, `leafCount_ex1203_rec`, `leafCount_ex1203_zero_rec`,
  `specCharPolyReal_ex1203`, `specDomRoot_ex1203_bounds`, `ex1203_leafCount_div_tendsto`,
  `ex1203_limit_approx`.

## Formalization Notes

* Appendix A.2 (`TreeStuff.tex`, line 1521, `arXiv:2203.09340v2`): prints the second nested
  argument as `n - s - 1 - L_{T,s}(n - 2) - L_{T,s}(n - s - 2 - L_{T,s}(n - 2))`, omitting the
  second `- s` subtraction required by depth `μ_1 = 2` (`n - 2 * s - 1 - ...`). Refuted at
  `s = 1, n = 10` in `erratum_fibNestedRec_counterexample` (`5 ≠ 4`) and repaired in
  `fibNestedRhs` / `leafCount_fib_rec`.
* Appendix A.3 (`TreeStuff.tex`, lines 1588–1603, `arXiv:2203.09340v2`): omits all `- s` shifts
  in the nested arguments of the six-term recurrence while indexing the sequence as `L_{T,s}`,
  matching only the `s = 0` case (`leafCount_ex1203_zero_rec`). Refuted at `s = 1, n = 100` in
  `erratum_ex1203NestedRec_counterexample` (`54 ≠ 51`) and repaired in `ex1203NestedRhs` /
  `leafCount_ex1203_rec`.
-/

public section

namespace Papers.arxiv_2203_09340

open Filter Polynomial SkeletonNode

private def natStep (s : ℕ) (C : ℕ → ℕ) (x : ℕ) : ℕ :=
  x - s - C (x - 1)

private theorem natAbs_nestedArg_leafCount (a : LinearRecSpec) (s : ℕ) {n l d : ℕ}
    (htn : firstLeafLabel a s (a.seq a.order) < n)
    (hl : l < a.totalLambda) (hd : d ≤ a.mu l) :
    (nestedArg (liftNat (leafCount a s)) n d s l).natAbs =
      (natStep s (leafCount a s))^[d] (n - l) := by
  induction d with
  | zero =>
    have hs2 := shift_add_two_le_nestedArg_leafCount a s htn hl (a.mu_pos l)
    rw [nestedArg_zero] at hs2 ⊢
    simp only [Function.iterate_zero, id_eq]
    omega
  | succ d ih =>
    have hd_lt : d < a.mu l := Nat.lt_of_succ_le hd
    have hs2 := shift_add_two_le_nestedArg_leafCount a s htn hl hd_lt
    have h1 := one_le_nestedArg_leafCount a s htn hl hd
    set R : ℤ := nestedArg (liftNat (leafCount a s)) n d s l
    set M : ℕ := R.natAbs
    have hRM : R = (M : ℤ) := by omega
    have hM_sub : (M : ℤ) - 1 = ((M - 1 : ℕ) : ℤ) := by omega
    rw [nestedArg_succ] at h1 ⊢
    change 1 ≤ R - s - liftNat (leafCount a s) (R - 1) at h1
    change (R - s - liftNat (leafCount a s) (R - 1)).natAbs = _
    rw [hRM, hM_sub, liftNat_natCast] at h1 ⊢
    rw [Function.iterate_succ_apply', ← ih hd_lt.le]
    rw [natStep]
    omega

/-! ### 1. Geometric Recurrences `a_n = λ * a_{n-1}` (`λ ≥ 2`) -/

section ConstMulExample

private theorem constMul_order (lam : ℕ) (hlam : 2 ≤ lam) :
    (LinearRecSpec.constMul lam hlam).order = 1 :=
  rfl

private theorem constMul_coeff_one (lam : ℕ) (hlam : 2 ≤ lam) :
    (LinearRecSpec.constMul lam hlam).coeff 1 = lam := by
  rw [LinearRecSpec.coeff_eq_getElem _ le_rfl (constMul_order lam hlam).ge]
  rfl

private theorem constMul_totalLambda (lam : ℕ) (hlam : 2 ≤ lam) :
    (LinearRecSpec.constMul lam hlam).totalLambda = lam := by
  rw [LinearRecSpec.totalLambda_def, constMul_order, LinearRecSpec.bigLambda_def,
    Finset.Icc_self, Finset.sum_singleton, constMul_coeff_one]

/-- Sequence formula for `a_n = λ * a_{n-1}` (`λ ≥ 2`): `a_i = λ^i` for all `i : ℕ`. -/
theorem constMul_seq (lam : ℕ) (hlam : 2 ≤ lam) (i : ℕ) :
    (LinearRecSpec.constMul lam hlam).seq i = lam ^ i := by
  let a := LinearRecSpec.constMul lam hlam
  induction i with
  | zero =>
    rw [Nat.cast_zero, a.seq_le_zero le_rfl, pow_zero]
  | succ i ih =>
    rw [a.seq_nat_rec (Nat.succ_pos i), constMul_order, Finset.Icc_self, Finset.sum_singleton,
      constMul_coeff_one]
    have hsub : ((i + 1 : ℕ) : ℤ) - (1 : ℕ) = (i : ℤ) := by omega
    rw [hsub, ih, pow_succ']

/-- Finite trees `T_j` for `a_n = λ * a_{n-1}` (`λ ≥ 2`) are perfect `λ`-ary trees of height `j`
(`j + 1` levels) with `λ^j` leaves. -/
theorem constMul_finiteTree_spec (lam : ℕ) (hlam : 2 ≤ lam) (j : ℕ) :
    let a := LinearRecSpec.constMul lam hlam
    IsPerfectTree (finiteTree a j) ∧
      (finiteTree a j).height = j ∧
      (finiteTree a j).numLeaves = lam ^ j ∧
      ∀ (p : List ℕ) (hp : IsPath (finiteTree a j) p),
        ¬ (subtreeAt (finiteTree a j) p hp).IsLeaf →
          (subtreeAt (finiteTree a j) p hp).children.length = lam := by
  intro a
  refine ⟨isPerfectTree_finiteTree a j, height_finiteTree a j, ?_, ?_⟩
  · rw [numLeaves_finiteTree, finiteSubtreeLeafCount_self, constMul_seq, constMul_seq,
      constMul_totalLambda]
    have hmul : lam ^ (j + 1) - lam ^ j = (lam - 1) * lam ^ j := by
      rw [pow_succ', Nat.sub_mul, one_mul]
    rw [hmul]
    exact Nat.mul_div_cancel_left (lam ^ j) (by omega)
  · intro p hp hnl
    rw [children_length_subtreeAt_finiteTree a j hp hnl,
      a.bigLambda_eq_totalLambda_of_le (by rw [constMul_order]; omega),
      constMul_totalLambda]

/-- Every non-leaf node in the infinite skeleton `T` for `a_n = λ * a_{n-1}` has `λ` children. -/
theorem constMul_skeleton_children_length (lam : ℕ) (hlam : 2 ≤ lam)
    (v : SkeletonNode (LinearRecSpec.constMul lam hlam)) (hv : ¬ v.isLeaf) :
    v.children.length = lam := by
  let a := LinearRecSpec.constMul lam hlam
  rcases nodeCategory_trichotomy v with ⟨hl, _⟩ | ⟨_, hs, _⟩ | ⟨_, _, hreg⟩
  · exact absurd hl hv
  · rw [isSupernode_children_length hs, constMul_totalLambda]
  · rw [regular_children_length hreg,
      a.bigLambda_eq_totalLambda_of_le (by rw [constMul_order]; omega),
      constMul_totalLambda]

/-- The `a`-Zeckendorf representation system for `a_n = λ * a_{n-1}` is a place-value system. -/
theorem isPlaceValueRep_constMul (lam : ℕ) (hlam : 2 ≤ lam) :
    IsPlaceValueRep (LinearRecSpec.constMul lam hlam) :=
  (isPlaceValueRep_iff (LinearRecSpec.constMul lam hlam)).mpr (Or.inl (constMul_order lam hlam))

/-- For `a_n = λ * a_{n-1}`, the `a`-Zeckendorf representation of `N ≥ 1` is the base-`λ`
representation of `N`. -/
theorem constMul_base_lam_rep (lam : ℕ) (hlam : 2 ≤ lam) {N : ℕ} (hN : 1 ≤ N) :
    let a := LinearRecSpec.constMul lam hlam
    evalPlaceVal (fun i ↦ lam ^ i) (aZeckRep a N).digits = N ∧
      ∀ x ∈ (aZeckRep a N).digits, x < lam := by
  intro a
  obtain ⟨c, hc⟩ := isPlaceValueRep_constMul lam hlam
  have hc_fun : c = fun i ↦ lam ^ i := by
    ext i
    rw [eq_seq_of_isPlaceValueSeq hc i, constMul_seq]
  have hev := hc.2.2 N hN
  rw [hc_fun] at hev
  refine ⟨hev.symm, fun x hx ↦ ?_⟩
  rw [← constMul_totalLambda lam hlam]
  exact (aZeckRep a N).isAZeck.lt_totalLambda hx

/-- Frequency of `N ≥ 1` in `(L_{T,s}(n))_{n ≥ 1}` for `a_n = λ * a_{n-1}`
(`Proposition prop:ztreecount`). -/
theorem constMul_seqFreq (lam : ℕ) (hlam : 2 ≤ lam) (s : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    let a := LinearRecSpec.constMul lam hlam
    seqFreq (leafCount a s) N =
      1 + trailingZeros (aZeckRep a N).digits +
        @ite ℕ (∃ t : ℕ, N = lam ^ t) (Classical.propDecidable _) s 0 := by
  intro a
  classical
  rw [seqFreq_leafCount_eq_nat a s hN]
  have hex : (∃ i : ℕ, N = a.seq i) ↔ ∃ t : ℕ, N = lam ^ t :=
    ⟨fun ⟨i, hi⟩ ↦ ⟨i, (constMul_seq lam hlam i) ▸ hi⟩,
     fun ⟨t, ht⟩ ↦ ⟨t, (constMul_seq lam hlam t).symm ▸ ht⟩⟩
  by_cases h1 : ∃ i : ℕ, N = a.seq i <;> by_cases h2 : ∃ t : ℕ, N = lam ^ t
  · simp [h1, h2]
  · exact absurd (hex.mp h1) h2
  · exact absurd (hex.mpr h2) h1
  · simp [h1, h2]

/-- Frequency of `λ^t` in `(L_{T,s}(n))_{n ≥ 1}` for `a_n = λ * a_{n-1}` equals `t + 1 + s`. -/
theorem constMul_seqFreq_pow (lam : ℕ) (hlam : 2 ≤ lam) (s t : ℕ) :
    seqFreq (leafCount (LinearRecSpec.constMul lam hlam) s) (lam ^ t) = t + 1 + s := by
  classical
  let a := LinearRecSpec.constMul lam hlam
  have hpow : 1 ≤ lam ^ t := Nat.one_le_pow t lam (by omega)
  rw [constMul_seqFreq lam hlam s hpow]
  have hex : ∃ t' : ℕ, lam ^ t = lam ^ t' := ⟨t, rfl⟩
  have hdig : (aZeckRep a (lam ^ t)).digits = [1] ++ List.replicate t 0 := by
    rw [← constMul_seq lam hlam t, digits_aZeckRep_seq]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hex h, hdig, trailingZeros_append_replicate_zero,
    trailingZeros_singleton]
  simp only [Nat.one_ne_zero, ↓reduceIte, zero_add]
  omega

/-- Dominant root `κ` of `a_n = λ * a_{n-1}` is `λ`. -/
theorem specDomRoot_constMul (lam : ℕ) (hlam : 2 ≤ lam) :
    specDomRoot (LinearRecSpec.constMul lam hlam) = (lam : ℝ) := by
  let a := LinearRecSpec.constMul lam hlam
  have hroot : (specCharPolyReal a).IsRoot (lam : ℝ) := by
    rw [IsRoot.def, eval_specCharPolyReal, constMul_order, Finset.Icc_self, Finset.sum_singleton,
      constMul_coeff_one]
    simp
  have hpos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (by omega : 0 < lam)
  exact (eq_specDomRoot_of_isRoot a hpos hroot).symm

/-- Asymptotic density of `(L_{T,s}(n))` for `a_n = λ * a_{n-1}` is `1 - 1 / λ`. -/
theorem constMul_leafCount_div_tendsto (lam : ℕ) (hlam : 2 ≤ lam) (s : ℕ) :
    Tendsto (fun n : ℕ ↦ (leafCount (LinearRecSpec.constMul lam hlam) s n : ℝ) / n)
      atTop (nhds (1 - 1 / (lam : ℝ))) := by
  simpa [specDomRoot_constMul lam hlam] using
    leafCount_div_tendsto (LinearRecSpec.constMul lam hlam) s

/-- Generalized Conolly sequences satisfy `genConolly s n / n → 1 / 2` as `n → ∞`. -/
theorem genConolly_div_tendsto (s : ℕ) :
    Tendsto (fun n : ℕ ↦ (genConolly s n : ℝ) / n) atTop (nhds (1 / 2)) := by
  have h := constMul_leafCount_div_tendsto 2 le_rfl s
  change Tendsto (fun n : ℕ ↦ (leafCount LinearRecSpec.conolly s n : ℝ) / n) atTop
    (nhds (1 - 1 / (2 : ℝ))) at h
  rw [leafCount_conolly_eq s] at h
  simpa only [show (1 : ℝ) - 1 / (2 : ℝ) = 1 / 2 by norm_num] using h

/-- The Conolly sequence satisfies `conollySeq n / n → 1 / 2` as `n → ∞`. -/
theorem conollySeq_div_tendsto :
    Tendsto (fun n : ℕ ↦ (conollySeq n : ℝ) / n) atTop (nhds (1 / 2)) :=
  genConolly_div_tendsto 0

/-- The Tanny sequence satisfies `tannySeq n / n → 1 / 2` as `n → ∞`. -/
theorem tannySeq_div_tendsto :
    Tendsto (fun n : ℕ ↦ (tannySeq n : ℝ) / n) atTop (nhds (1 / 2)) :=
  genConolly_div_tendsto 1

end ConstMulExample

/-! ### 2. Fibonacci Recurrence `a_n = a_{n-1} + a_{n-2}` (`fib_example.tex`) -/

section FibExample

private theorem fib_order : LinearRecSpec.fib.order = 2 :=
  rfl

private theorem fib_coeff_one : LinearRecSpec.fib.coeff 1 = 1 :=
  rfl

private theorem fib_coeff_two : LinearRecSpec.fib.coeff 2 = 1 :=
  rfl

private theorem fib_totalLambda : LinearRecSpec.fib.totalLambda = 2 := by
  decide

/-- Sequence formula for `LinearRecSpec.fib`: `a_i = Nat.fib (i + 2)` for all `i : ℕ`. -/
theorem fib_seq (i : ℕ) : LinearRecSpec.fib.seq i = Nat.fib (i + 2) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | _ | k
    · rw [Nat.cast_zero, LinearRecSpec.fib.seq_le_zero le_rfl, Nat.zero_add, Nat.fib_two]
    · rw [Nat.cast_one, LinearRecSpec.fib.seq_one_eq_totalLambda, fib_totalLambda]
      simp [Nat.fib_add_two]
    · rw [LinearRecSpec.fib.seq_nat_rec (Nat.succ_pos _), fib_order,
        show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
        fib_coeff_one, fib_coeff_two, one_mul, one_mul]
      have h1 : ((k + 2 : ℕ) : ℤ) - (1 : ℕ) = ((k + 1 : ℕ) : ℤ) := by omega
      have h2 : ((k + 2 : ℕ) : ℤ) - (2 : ℕ) = (k : ℤ) := by omega
      rw [h1, h2, ih (k + 1) (by omega), ih k (by omega)]
      rw [add_comm, ← Nat.fib_add_two]

/-- At index `-1`, `LinearRecSpec.fib.seq (-1) = 1`. -/
theorem fib_seq_neg_one : LinearRecSpec.fib.seq (-1) = 1 :=
  LinearRecSpec.fib.seq_le_zero (by omega)

/-- The `j`-generation Fibonacci rabbit tree `T_j` has `Nat.fib (j + 1)` leaves. -/
theorem fib_finiteTree_numLeaves (j : ℕ) :
    (finiteTree LinearRecSpec.fib j).numLeaves = Nat.fib (j + 1) := by
  rw [numLeaves_finiteTree, finiteSubtreeLeafCount_self, fib_totalLambda, fib_seq (j + 1),
    fib_seq j, Nat.fib_add_two (n := j + 1), show j + 1 + 1 = j + 2 by omega,
    Nat.add_sub_cancel]
  norm_num

/-- Skeleton child counts for Fibonacci (`fib_example.tex`): supernodes have `2` children,
immature (`nodeType = 1`) regular nodes have `1` child, and mature (`nodeType = 0`) regular nodes
have `2` children. -/
theorem fib_skeleton_child_counts (v : SkeletonNode LinearRecSpec.fib) (hv : ¬ v.isLeaf) :
    (v.isSupernode → v.children.length = 2) ∧
      (v.isRegular ∧ v.nodeType = 1 → v.children.length = 1) ∧
      (v.isRegular ∧ v.nodeType = 0 → v.children.length = 2) := by
  refine ⟨fun hs ↦ ?_, fun ⟨hreg, ht1⟩ ↦ ?_, fun ⟨hreg, ht0⟩ ↦ ?_⟩
  · rw [isSupernode_children_length hs, fib_totalLambda]
  · have hns : ¬ v.isSpecial := fun hsp ↦ by
      rw [isSpecial_iff_exists_special] at hsp
      obtain ⟨i, rfl⟩ := hsp
      cases i <;> simp at ht1
    have hspec := nonTypeZeroDist_spec hns
    have hd0 : v.nonTypeZeroDist = 0 := by
      by_contra hne
      have h0 := hspec.2 0 (Nat.pos_of_ne_zero hne)
      simp only [Function.iterate_zero, id_eq] at h0
      omega
    rw [regular_children_length hreg, hd0, zero_add]
    decide
  · have hns : ¬ v.isSpecial := fun hsp ↦ by
      rw [isSpecial_iff_exists_special] at hsp
      obtain ⟨i, rfl⟩ := hsp
      rcases i with _ | m
      · exact hreg.1 trivial
      · exact hreg.2 trivial
    have hspec := nonTypeZeroDist_spec hns
    have hd_pos : 1 ≤ v.nonTypeZeroDist := by
      by_contra h0
      have hd0 : v.nonTypeZeroDist = 0 := by omega
      have hne := hspec.1
      rw [hd0] at hne
      simp only [Function.iterate_zero, id_eq] at hne
      exact hne ht0
    rw [regular_children_length hreg,
      LinearRecSpec.fib.bigLambda_eq_totalLambda_of_le (by rw [fib_order]; omega),
      fib_totalLambda]

/-- Concrete checks for the 7-level skeleton prefix depicted in `fib_example.tex` (sub-skeletons
`0` through `6`): `53` total vertices and `21` leaves below `special LinearRecSpec.fib 6`. -/
theorem fib_example_tree_checks :
    (prefixNodes LinearRecSpec.fib 6).length = ∑ r ∈ Finset.Icc 0 6, Nat.fib (r + 2) ∧
      (prefixNodes LinearRecSpec.fib 6).length = 53 ∧
      Set.ncard { v : SkeletonNode LinearRecSpec.fib |
        IsAncestor LinearRecSpec.fib (special LinearRecSpec.fib 6) v ∧ v.isLeaf } = 21 := by
  have hlen : (prefixNodes LinearRecSpec.fib 6).length =
      ∑ r ∈ Finset.Icc 0 6, Nat.fib (r + 2) := by
    rw [length_prefixNodes]
    exact Finset.sum_congr rfl fun r _ ↦ fib_seq r
  have hsum : ∑ r ∈ Finset.Icc 0 6, Nat.fib (r + 2) = 53 := by
    decide
  have hncard : Set.ncard { v : SkeletonNode LinearRecSpec.fib |
      IsAncestor LinearRecSpec.fib (special LinearRecSpec.fib 6) v ∧ v.isLeaf } = 21 := by
    rw [ncard_leaves_below_special, fib_seq]
    decide
  exact ⟨hlen, hlen.trans hsum, hncard⟩

/-- For `LinearRecSpec.fib`, `aZeckRep LinearRecSpec.fib N` is the standard Zeckendorf
representation of `N` with binary digits and no two adjacent `1`s. -/
theorem fib_zeckendorf_rep {N : ℕ} (hN : 1 ≤ N) :
    let d := (aZeckRep LinearRecSpec.fib N).digits
    evalPlaceVal (fun i ↦ Nat.fib (i + 2)) d = N ∧
      (∀ x ∈ d, x < 2) ∧
      ∀ (i : ℕ) (hi : i + 1 < d.length), ¬ (d[i] = 1 ∧ d[i + 1] = 1) := by
  intro d
  obtain ⟨c, hc⟩ := isPlaceValueRep_fib
  have hc_fun : c = fun i ↦ Nat.fib (i + 2) := by
    ext i
    rw [eq_seq_of_isPlaceValueSeq hc i, fib_seq]
  have hev := hc.2.2 N hN
  rw [hc_fun] at hev
  refine ⟨hev.symm, fun x hx ↦ ?_, fun i hi ⟨hi1, hi2⟩ ↦ ?_⟩
  · rw [← fib_totalLambda]
    exact (aZeckRep LinearRecSpec.fib N).isAZeck.lt_totalLambda hx
  · have hmu1 : LinearRecSpec.fib.mu 1 = 2 := by decide
    have hcond := (aZeckRep LinearRecSpec.fib N).isAZeck.2.2.2 (i + 1) hi (Nat.succ_pos i)
    dsimp only [d] at hi hi1 hi2
    simp only [List.getElem?_eq_getElem hi, Option.getD_some, hi2, hmu1] at hcond
    have h0 := hcond.2 i (Nat.lt_succ_self i) (by omega)
    simp only [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi), Option.getD_some, hi1] at h0
    omega

/-- Frequency of `N ≥ 1` in `(L_{T,s}(n))_{n ≥ 1}` for Fibonacci. -/
theorem fib_seqFreq_eq (s : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    seqFreq (leafCount LinearRecSpec.fib s) N =
      1 + trailingZeros (aZeckRep LinearRecSpec.fib N).digits +
        @ite ℕ (∃ t : ℕ, N = Nat.fib (t + 2)) (Classical.propDecidable _) s 0 := by
  classical
  rw [seqFreq_leafCount_eq_nat LinearRecSpec.fib s hN]
  have hex : (∃ i : ℕ, N = LinearRecSpec.fib.seq i) ↔ ∃ t : ℕ, N = Nat.fib (t + 2) :=
    ⟨fun ⟨i, hi⟩ ↦ ⟨i, (fib_seq i) ▸ hi⟩,
     fun ⟨t, ht⟩ ↦ ⟨t, (fib_seq t).symm ▸ ht⟩⟩
  by_cases h1 : ∃ i : ℕ, N = LinearRecSpec.fib.seq i <;>
    by_cases h2 : ∃ t : ℕ, N = Nat.fib (t + 2)
  · simp [h1, h2]
  · exact absurd (hex.mp h1) h2
  · exact absurd (hex.mpr h2) h1
  · simp [h1, h2]

/-- Frequency of `Nat.fib (t + 2)` in `(L_{T,s}(n))_{n ≥ 1}` for Fibonacci equals `t + 1 + s`. -/
theorem fib_seqFreq_fib (s t : ℕ) :
    seqFreq (leafCount LinearRecSpec.fib s) (Nat.fib (t + 2)) = t + 1 + s := by
  classical
  have hfib_pos : 1 ≤ Nat.fib (t + 2) := by
    rw [← fib_seq t]
    exact LinearRecSpec.fib.one_le_seq t
  rw [fib_seqFreq_eq s hfib_pos]
  have hex : ∃ t' : ℕ, Nat.fib (t + 2) = Nat.fib (t' + 2) := ⟨t, rfl⟩
  have hdig : (aZeckRep LinearRecSpec.fib (Nat.fib (t + 2))).digits =
      [1] ++ List.replicate t 0 := by
    rw [← fib_seq t, digits_aZeckRep_seq]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hex h, hdig, trailingZeros_append_replicate_zero,
    trailingZeros_singleton]
  simp only [Nat.one_ne_zero, ↓reduceIte, zero_add]
  omega

/-- Repaired nested recurrence right-hand side for Fibonacci (`TreeStuff.tex:1521` with the
missing second `- s` restored at depth `μ_1 = 2`). -/
def fibNestedRhs (s : ℕ) (C : ℕ → ℕ) (n : ℕ) : ℕ :=
  C (n - s - C (n - 1)) + C (n - 2 * s - 1 - C (n - 2) - C (n - s - 2 - C (n - 2)))

/-- Definitional equality for `fibNestedRhs`. -/
theorem fibNestedRhs_def (s : ℕ) (C : ℕ → ℕ) (n : ℕ) :
    fibNestedRhs s C n =
      C (n - s - C (n - 1)) + C (n - 2 * s - 1 - C (n - 2) - C (n - s - 2 - C (n - 2))) := by
  rfl

/-- For `n > firstLeafLabel LinearRecSpec.fib s 3`, `leafCount LinearRecSpec.fib s n` satisfies
the repaired Fibonacci nested recurrence `fibNestedRhs`. -/
theorem leafCount_fib_rec (s : ℕ) {n : ℕ} (hn : firstLeafLabel LinearRecSpec.fib s 3 < n) :
    leafCount LinearRecSpec.fib s n = fibNestedRhs s (leafCount LinearRecSpec.fib s) n := by
  have hord_seq : LinearRecSpec.fib.seq LinearRecSpec.fib.order = 3 := by
    rw [fib_order, fib_seq]
    decide
  have htn : firstLeafLabel LinearRecSpec.fib s
      (LinearRecSpec.fib.seq LinearRecSpec.fib.order) < n := by
    simpa [hord_seq] using hn
  have hmu0 : LinearRecSpec.fib.mu 0 = 1 := by simp
  have hmu1 : LinearRecSpec.fib.mu 1 = 2 := by decide
  rw [leafCount_rec_of_gt_firstLeafLabel LinearRecSpec.fib s htn, fib_totalLambda,
    Finset.sum_range_succ, Finset.sum_range_one]
  rw [natAbs_nestedArg_leafCount LinearRecSpec.fib s htn (by decide : 0 < 2) le_rfl,
    natAbs_nestedArg_leafCount LinearRecSpec.fib s htn (by decide : 1 < 2) le_rfl,
    hmu0, hmu1]
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, Nat.sub_zero,
    natStep]
  rw [fibNestedRhs_def, show n - 1 - 1 = n - 2 by omega]
  have harg :
      (n - 1 - s - leafCount LinearRecSpec.fib s (n - 2)) - 1 =
        n - s - 2 - leafCount LinearRecSpec.fib s (n - 2) := by
    omega
  rw [harg]
  have harg2 :
      n - 1 - s - leafCount LinearRecSpec.fib s (n - 2) - s -
          leafCount LinearRecSpec.fib s (n - s - 2 - leafCount LinearRecSpec.fib s (n - 2)) =
        n - 2 * s - 1 - leafCount LinearRecSpec.fib s (n - 2) -
          leafCount LinearRecSpec.fib s (n - s - 2 - leafCount LinearRecSpec.fib s (n - 2)) := by
    omega
  rw [harg2]

private theorem fib_one_fll_values :
    firstLeafLabel LinearRecSpec.fib 1 1 = 1 ∧
      firstLeafLabel LinearRecSpec.fib 1 2 = 3 ∧
      firstLeafLabel LinearRecSpec.fib 1 3 = 6 ∧
      firstLeafLabel LinearRecSpec.fib 1 4 = 10 := by
  have h1 : firstLeafLabel LinearRecSpec.fib 1 1 = 1 := firstLeafLabel_one _ _
  have h2 : firstLeafLabel LinearRecSpec.fib 1 2 = 3 := firstLeafLabel_two _ _
  have hseq1 : LinearRecSpec.fib.seq (1 : ℕ) = 2 := by
    rw [fib_seq]
    decide
  have hseq2 : LinearRecSpec.fib.seq (2 : ℕ) = 3 := by
    rw [fib_seq]
    decide
  have hsub2 :
      firstLeafLabel LinearRecSpec.fib 1 3 - firstLeafLabel LinearRecSpec.fib 1 2 = 3 := by
    rw [firstLeafLabel_succ_sub_eq LinearRecSpec.fib 1 (by omega)]
    have hex : ∃ i : ℤ, (2 : ℕ) = LinearRecSpec.fib.seq i := ⟨(1 : ℕ), hseq1.symm⟩
    have hdig : (aZeckRep LinearRecSpec.fib 2).digits = [1, 0] := by
      rw [← hseq1, digits_aZeckRep_seq]
      rfl
    have htz : trailingZeros [1, 0] = 1 := by decide
    simp only [hex, ↓reduceIte, hdig, htz]
  have hle2 : firstLeafLabel LinearRecSpec.fib 1 2 ≤ firstLeafLabel LinearRecSpec.fib 1 3 :=
    firstLeafLabel_mono _ _ (by omega)
  have h3 : firstLeafLabel LinearRecSpec.fib 1 3 = 6 := by omega
  have hsub3 :
      firstLeafLabel LinearRecSpec.fib 1 4 - firstLeafLabel LinearRecSpec.fib 1 3 = 4 := by
    rw [firstLeafLabel_succ_sub_eq LinearRecSpec.fib 1 (by omega)]
    have hex : ∃ i : ℤ, (3 : ℕ) = LinearRecSpec.fib.seq i := ⟨(2 : ℕ), hseq2.symm⟩
    have hdig : (aZeckRep LinearRecSpec.fib 3).digits = [1, 0, 0] := by
      rw [← hseq2, digits_aZeckRep_seq]
      rfl
    have htz : trailingZeros [1, 0, 0] = 2 := by decide
    simp only [hex, ↓reduceIte, hdig, htz]
  have hle3 : firstLeafLabel LinearRecSpec.fib 1 3 ≤ firstLeafLabel LinearRecSpec.fib 1 4 :=
    firstLeafLabel_mono _ _ (by omega)
  exact ⟨h1, h2, h3, by omega⟩

/-- Counterexample witnessing the Appendix A.2 erratum (`TreeStuff.tex:1521`): at `s = 1, n = 10`,
`L_{T,1}(10) = 4`, whereas Fox's printed formula evaluates to `5 ≠ 4`. -/
theorem erratum_fibNestedRec_counterexample :
    let s := 1
    let C := leafCount LinearRecSpec.fib s
    let foxRhs :=
      C (10 - s - C (10 - 1)) + C (10 - s - 1 - C (10 - 2) - C (10 - s - 2 - C (10 - 2)))
    firstLeafLabel LinearRecSpec.fib s (LinearRecSpec.fib.seq 2) < 10 ∧
      C 10 = 4 ∧
      foxRhs = 5 ∧
      foxRhs ≠ C 10 := by
  intro s C foxRhs
  obtain ⟨_, h2, h3, h4⟩ := fib_one_fll_values
  have hfib2 : LinearRecSpec.fib.seq (2 : ℕ) = 3 := by
    rw [fib_seq]
    decide
  have hC_interval : ∀ {N m : ℕ},
      firstLeafLabel LinearRecSpec.fib 1 N ≤ m →
      m < firstLeafLabel LinearRecSpec.fib 1 (N + 1) → C m = N := by
    intro N m hlo hhi
    have h1 := (firstLeafLabel_le_iff LinearRecSpec.fib 1 N m).mp hlo
    have h2' := (lt_firstLeafLabel_iff LinearRecSpec.fib 1 (N + 1) m).mp hhi
    change N ≤ C m at h1
    change C m < N + 1 at h2'
    omega
  have hC4 : C 4 = 2 := hC_interval (by rw [h2]; omega) (by rw [h3]; omega)
  have hC6 : C 6 = 3 := by
    have h := leafCount_firstLeafLabel LinearRecSpec.fib 1 3
    rw [h3] at h
    exact h
  have hC8 : C 8 = 3 := hC_interval (by rw [h3]; omega) (by rw [h4]; omega)
  have hC9 : C 9 = 3 := hC_interval (by rw [h3]; omega) (by rw [h4]; omega)
  have hC10 : C 10 = 4 := by
    have h := leafCount_firstLeafLabel LinearRecSpec.fib 1 4
    rw [h4] at h
    exact h
  have hfox : foxRhs = 5 := by
    dsimp only [foxRhs, s]
    rw [show 10 - 1 = 9 by omega, show 10 - 2 = 8 by omega, hC9, hC8]
    rw [show 9 - 3 = 6 by omega, show 10 - 1 - 2 - 3 = 4 by omega, hC4]
    rw [show 10 - 1 - 1 - 3 - 2 = 3 by omega, hC6,
      show C 3 = 2 from leafCount_s_add_two LinearRecSpec.fib 1]
  refine ⟨?_, hC10, hfox, by omega⟩
  change firstLeafLabel LinearRecSpec.fib 1 (LinearRecSpec.fib.seq (2 : ℕ)) < 10
  rw [hfib2, h3]
  omega

/-- Dominant root `κ` of `LinearRecSpec.fib` is `Real.goldenRatio`. -/
theorem specDomRoot_fib : specDomRoot LinearRecSpec.fib = Real.goldenRatio := by
  have hroot : (specCharPolyReal LinearRecSpec.fib).IsRoot Real.goldenRatio := by
    rw [IsRoot.def, eval_specCharPolyReal, fib_order, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide), fib_coeff_one, fib_coeff_two]
    simp only [Nat.cast_one, one_mul, Nat.sub_self, pow_zero, show (2 : ℕ) - 1 = 1 from rfl,
      pow_one]
    linarith [Real.goldenRatio_sq]
  exact (eq_specDomRoot_of_isRoot LinearRecSpec.fib Real.goldenRatio_pos hroot).symm

/-- Asymptotic density of `(L_{T,s}(n))` for Fibonacci is `1 - 1 / Real.goldenRatio`. -/
theorem fib_leafCount_div_tendsto (s : ℕ) :
    Tendsto (fun n : ℕ ↦ (leafCount LinearRecSpec.fib s n : ℝ) / n)
      atTop (nhds (1 - 1 / Real.goldenRatio)) := by
  simpa [specDomRoot_fib] using leafCount_div_tendsto LinearRecSpec.fib s

/-- Numerical verification `|1 - 1 / κ - 0.381966| < 1e-6` for `LinearRecSpec.fib`. -/
theorem fib_limit_approx :
    |1 - 1 / specDomRoot LinearRecSpec.fib - 0.381966| < 1e-6 := by
  rw [specDomRoot_fib]
  have hval : 1 - 1 / Real.goldenRatio = 2 - Real.goldenRatio := by
    rw [one_div, Real.inv_goldenRatio]
    ring
  have hsqrt_nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hsqrt_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hlow : (2.236066 : ℝ) < Real.sqrt 5 := by nlinarith
  have hhigh : Real.sqrt 5 < (2.236070 : ℝ) := by nlinarith
  rw [hval, abs_lt]
  dsimp only [Real.goldenRatio]
  constructor <;> linarith

end FibExample

/-! ### 3. Recurrence `a_n = a_{n-1} + 2 a_{n-2} + 3 a_{n-4}` (`ex1203`) -/

section Ex1203Example

private theorem ex1203_order : LinearRecSpec.ex1203.order = 4 :=
  rfl

private theorem ex1203_totalLambda : LinearRecSpec.ex1203.totalLambda = 6 :=
  LinearRecSpec.ex1203_checks.1.2.2.2

private theorem ex1203_seq_vals :
    LinearRecSpec.ex1203.seq (0 : ℕ) = 1 ∧ LinearRecSpec.ex1203.seq (1 : ℕ) = 6 ∧
      LinearRecSpec.ex1203.seq (2 : ℕ) = 11 ∧ LinearRecSpec.ex1203.seq (3 : ℕ) = 26 ∧
      LinearRecSpec.ex1203.seq (4 : ℕ) = 51 ∧ LinearRecSpec.ex1203.seq (5 : ℕ) = 121 ∧
      LinearRecSpec.ex1203.seq (6 : ℕ) = 256 := by
  have h := LinearRecSpec.ex1203_checks.2.2
  change
    [LinearRecSpec.ex1203.seq (0 : ℕ), LinearRecSpec.ex1203.seq (1 : ℕ),
      LinearRecSpec.ex1203.seq (2 : ℕ), LinearRecSpec.ex1203.seq (3 : ℕ),
      LinearRecSpec.ex1203.seq (4 : ℕ), LinearRecSpec.ex1203.seq (5 : ℕ),
      LinearRecSpec.ex1203.seq (6 : ℕ)] = [1, 6, 11, 26, 51, 121, 256] at h
  simp only [List.cons.injEq, and_true] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

private theorem ex1203_seq_seven : LinearRecSpec.ex1203.seq (7 : ℕ) = 576 := by
  obtain ⟨_, _, _, h3, _, h5, h6⟩ := ex1203_seq_vals
  rw [LinearRecSpec.ex1203.seq_nat_rec (by omega), ex1203_order]
  have hc1 : LinearRecSpec.ex1203.coeff 1 = 1 := rfl
  have hc2 : LinearRecSpec.ex1203.coeff 2 = 2 := rfl
  have hc3 : LinearRecSpec.ex1203.coeff 3 = 0 := rfl
  have hc4 : LinearRecSpec.ex1203.coeff 4 = 3 := rfl
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 4),
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    hc1, hc2, hc3, hc4]
  have hs6 : ((7 : ℕ) : ℤ) - (1 : ℕ) = (6 : ℕ) := rfl
  have hs5 : ((7 : ℕ) : ℤ) - (2 : ℕ) = (5 : ℕ) := rfl
  have hs3 : ((7 : ℕ) : ℤ) - (4 : ℕ) = (3 : ℕ) := rfl
  rw [hs6, hs5, hs3, h6, h5, h3]
  omega

/-- Leaf counts `[1, 1, 3, 5, 14, 27, 64]` and vertex counts `[1, 2, 5, 10, 24, 51, 115]` of
`finiteTree LinearRecSpec.ex1203 j` for `j = 0..6`
(`other_example_t0.tex`–`other_example_t6.tex`). -/
theorem ex1203_finiteTree_counts :
    (List.range 7).map (fun j ↦ (finiteTree LinearRecSpec.ex1203 j).numLeaves) =
        [1, 1, 3, 5, 14, 27, 64] ∧
      (List.range 7).map (fun j ↦ (finiteTree LinearRecSpec.ex1203 j).nodeCount) =
        [1, 2, 5, 10, 24, 51, 115] := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := ex1203_seq_vals
  have h7 : LinearRecSpec.ex1203.seq (7 : ℕ) = 576 := ex1203_seq_seven
  have hl : ∀ j, (finiteTree LinearRecSpec.ex1203 j).numLeaves =
      (LinearRecSpec.ex1203.seq (j + 1 : ℕ) - LinearRecSpec.ex1203.seq j) / 5 := fun j ↦ by
    rw [numLeaves_finiteTree, finiteSubtreeLeafCount_self, ex1203_totalLambda]
  have hn : ∀ j, (finiteTree LinearRecSpec.ex1203 j).nodeCount =
      ∑ r ∈ Finset.Icc 0 j, (finiteTree LinearRecSpec.ex1203 r).numLeaves := fun j ↦ by
    rw [nodeCount_finiteTree]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [numLeaves_finiteTree]
  have hl0 : (finiteTree LinearRecSpec.ex1203 0).numLeaves = 1 := by rw [hl 0, h0, h1]
  have hl1 : (finiteTree LinearRecSpec.ex1203 1).numLeaves = 1 := by rw [hl 1, h1, h2]
  have hl2 : (finiteTree LinearRecSpec.ex1203 2).numLeaves = 3 := by rw [hl 2, h2, h3]
  have hl3 : (finiteTree LinearRecSpec.ex1203 3).numLeaves = 5 := by rw [hl 3, h3, h4]
  have hl4 : (finiteTree LinearRecSpec.ex1203 4).numLeaves = 14 := by rw [hl 4, h4, h5]
  have hl5 : (finiteTree LinearRecSpec.ex1203 5).numLeaves = 27 := by rw [hl 5, h5, h6]
  have hl6 : (finiteTree LinearRecSpec.ex1203 6).numLeaves = 64 := by rw [hl 6, h6, h7]
  have hr7 : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
  refine ⟨?_, ?_⟩
  · rw [hr7]
    simp only [List.map_cons, List.map_nil, hl0, hl1, hl2, hl3, hl4, hl5, hl6]
  · rw [hr7]
    simp only [List.map_cons, List.map_nil, hn, Finset.sum_Icc_succ_top (Nat.zero_le _),
      Finset.Icc_self, Finset.sum_singleton, hl0, hl1, hl2, hl3, hl4, hl5, hl6]

/-- Characterization of `ex1203`-valid digit rules (`TreeStuff.tex:1585`): every digit lies in
`{0, 1, 2, 3, 4, 5}`, every `1` or `2` is preceded by at least one `0`, and every `3`, `4`, or `5`
is preceded by at least three `0`s. -/
theorem ex1203_isAZeckWord_digit_rules {d : List ℕ} (hd : IsAZeckWord LinearRecSpec.ex1203 d) :
    (∀ x ∈ d, x < 6) ∧
      ∀ i < d.length - 1,
        ((msdDigit d i = 1 ∨ msdDigit d i = 2) → msdDigit d (i + 1) = 0) ∧
        (3 ≤ msdDigit d i →
          i + 3 ≤ d.length - 1 ∧
            msdDigit d (i + 1) = 0 ∧ msdDigit d (i + 2) = 0 ∧ msdDigit d (i + 3) = 0) := by
  refine ⟨fun x hx ↦ ex1203_totalLambda ▸ hd.lt_totalLambda hx, fun i hi ↦ ?_⟩
  have hlt_d : i < d.length := by omega
  have hlt_d1 : i + 1 < d.length := by omega
  have hp_lt : d.length - 1 - i < d.length := by omega
  have hp_pos : 0 < d.length - 1 - i := by omega
  have hcond := hd.2.2.2 (d.length - 1 - i) hp_lt hp_pos
  have hget_p : d[d.length - 1 - i]?.getD 0 = msdDigit d i := by
    rw [msdDigit_of_lt hlt_d, List.getElem?_eq_getElem hp_lt, Option.getD_some]
  have hdigit_lt : msdDigit d i < 6 := by
    rw [msdDigit_of_lt hlt_d]
    exact ex1203_totalLambda ▸ hd.lt_totalLambda (List.getElem_mem _)
  rw [hget_p] at hcond
  constructor
  · rintro (h1 | h2)
    · have hmu : LinearRecSpec.ex1203.mu (msdDigit d i) = 2 := by
        rw [h1]; decide
      rw [hmu] at hcond
      have hj := hcond.2 (d.length - 1 - (i + 1)) (by omega) (by omega)
      rw [List.getElem?_eq_getElem (by omega : d.length - 1 - (i + 1) < d.length),
        Option.getD_some] at hj
      rwa [msdDigit_of_lt hlt_d1]
    · have hmu : LinearRecSpec.ex1203.mu (msdDigit d i) = 2 := by
        rw [h2]; decide
      rw [hmu] at hcond
      have hj := hcond.2 (d.length - 1 - (i + 1)) (by omega) (by omega)
      rw [List.getElem?_eq_getElem (by omega : d.length - 1 - (i + 1) < d.length),
        Option.getD_some] at hj
      rwa [msdDigit_of_lt hlt_d1]
  · intro hge3
    have hmu : LinearRecSpec.ex1203.mu (msdDigit d i) = 4 := by
      rcases (by omega : msdDigit d i = 3 ∨ msdDigit d i = 4 ∨ msdDigit d i = 5) with
        h3 | h4 | h5
      · rw [h3]; decide
      · rw [h4]; decide
      · rw [h5]; decide
    rw [hmu] at hcond
    have hi3 : i + 3 ≤ d.length - 1 := by omega
    have hj1 := hcond.2 (d.length - 1 - (i + 1)) (by omega) (by omega)
    have hj2 := hcond.2 (d.length - 1 - (i + 2)) (by omega) (by omega)
    have hj3 := hcond.2 (d.length - 1 - (i + 3)) (by omega) (by omega)
    rw [List.getElem?_eq_getElem (by omega : d.length - 1 - (i + 1) < d.length),
      Option.getD_some] at hj1
    rw [List.getElem?_eq_getElem (by omega : d.length - 1 - (i + 2) < d.length),
      Option.getD_some] at hj2
    rw [List.getElem?_eq_getElem (by omega : d.length - 1 - (i + 3) < d.length),
      Option.getD_some] at hj3
    exact ⟨hi3,
      by rwa [msdDigit_of_lt (by omega)],
      by rwa [msdDigit_of_lt (by omega)],
      by rwa [msdDigit_of_lt (by omega)]⟩

/-- The `a`-Zeckendorf representation for `[1, 2, 0, 3]` is not a place-value system. -/
theorem ex1203_not_placeValue : ¬ IsPlaceValueRep LinearRecSpec.ex1203 :=
  not_isPlaceValueRep_ex1203

/-- Frequency of `N ≥ 1` in `(L_{T,s}(n))_{n ≥ 1}` for `[1, 2, 0, 3]`. -/
theorem ex1203_seqFreq_eq (s : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    seqFreq (leafCount LinearRecSpec.ex1203 s) N =
      1 + trailingZeros (aZeckRep LinearRecSpec.ex1203 N).digits +
        if ∃ t : ℕ, N = LinearRecSpec.ex1203.seq t then s else 0 := by
  rw [seqFreq_leafCount_eq_nat LinearRecSpec.ex1203 s hN]
  split_ifs <;> omega

/-- Six-term nested recurrence right-hand side for `LinearRecSpec.ex1203` with arbitrary shift `s`
(`μ = [1, 2, 2, 4, 4, 4]`, repairing the omitted `- s` terms on `TreeStuff.tex:1588–1603`). -/
def ex1203NestedRhs (s : ℕ) (C : ℕ → ℕ) (n : ℕ) : ℕ :=
  let step (x : ℕ) : ℕ := x - s - C (x - 1)
  let t3 := step (step (step (step (n - 3))))
  let t4 := step (step (step (step (n - 4))))
  let t5 := step (step (step (step (n - 5))))
  C (step n) + C (step (step (n - 1))) + C (step (step (n - 2))) + C t3 + C t4 + C t5

/-- Definitional equality for `ex1203NestedRhs`. -/
theorem ex1203NestedRhs_def (s : ℕ) (C : ℕ → ℕ) (n : ℕ) :
    ex1203NestedRhs s C n =
      let step (x : ℕ) : ℕ := x - s - C (x - 1)
      let t3 := step (step (step (step (n - 3))))
      let t4 := step (step (step (step (n - 4))))
      let t5 := step (step (step (step (n - 5))))
      C (step n) + C (step (step (n - 1))) + C (step (step (n - 2))) + C t3 + C t4 + C t5 := by
  rfl

/-- For every shift `s` and `n > firstLeafLabel LinearRecSpec.ex1203 s 51`, `leafCount`
satisfies the six-term nested recurrence `ex1203NestedRhs`. -/
theorem leafCount_ex1203_rec (s : ℕ) {n : ℕ}
    (hn : firstLeafLabel LinearRecSpec.ex1203 s 51 < n) :
    leafCount LinearRecSpec.ex1203 s n =
      ex1203NestedRhs s (leafCount LinearRecSpec.ex1203 s) n := by
  have hord_seq : LinearRecSpec.ex1203.seq LinearRecSpec.ex1203.order = 51 := by
    rw [ex1203_order]
    exact ex1203_seq_vals.2.2.2.2.1
  have htn : firstLeafLabel LinearRecSpec.ex1203 s
      (LinearRecSpec.ex1203.seq LinearRecSpec.ex1203.order) < n := by
    simpa [hord_seq] using hn
  have hmu0 : LinearRecSpec.ex1203.mu 0 = 1 := by decide
  have hmu1 : LinearRecSpec.ex1203.mu 1 = 2 := by decide
  have hmu2 : LinearRecSpec.ex1203.mu 2 = 2 := by decide
  have hmu3 : LinearRecSpec.ex1203.mu 3 = 4 := by decide
  have hmu4 : LinearRecSpec.ex1203.mu 4 = 4 := by decide
  have hmu5 : LinearRecSpec.ex1203.mu 5 = 4 := by decide
  rw [leafCount_rec_of_gt_firstLeafLabel LinearRecSpec.ex1203 s htn, ex1203_totalLambda,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  rw [natAbs_nestedArg_leafCount LinearRecSpec.ex1203 s htn (by decide : 0 < 6) le_rfl,
    natAbs_nestedArg_leafCount LinearRecSpec.ex1203 s htn (by decide : 1 < 6) le_rfl,
    natAbs_nestedArg_leafCount LinearRecSpec.ex1203 s htn (by decide : 2 < 6) le_rfl,
    natAbs_nestedArg_leafCount LinearRecSpec.ex1203 s htn (by decide : 3 < 6) le_rfl,
    natAbs_nestedArg_leafCount LinearRecSpec.ex1203 s htn (by decide : 4 < 6) le_rfl,
    natAbs_nestedArg_leafCount LinearRecSpec.ex1203 s htn (by decide : 5 < 6) le_rfl,
    hmu0, hmu1, hmu2, hmu3, hmu4, hmu5]
  rw [ex1203NestedRhs_def]
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, Nat.sub_zero,
    natStep]

/-- At shift `s = 0`, `leafCount LinearRecSpec.ex1203 0` satisfies Fox's literal printed
recurrence (`TreeStuff.tex:1588–1603`) for `n > firstLeafLabel LinearRecSpec.ex1203 0 51`. -/
theorem leafCount_ex1203_zero_rec {n : ℕ}
    (hn : firstLeafLabel LinearRecSpec.ex1203 0 51 < n) :
    leafCount LinearRecSpec.ex1203 0 n =
      ex1203NestedRhs 0 (leafCount LinearRecSpec.ex1203 0) n :=
  leafCount_ex1203_rec 0 hn

private theorem ex1203_one_fll_values :
    firstLeafLabel LinearRecSpec.ex1203 1 2 = 3 ∧
      firstLeafLabel LinearRecSpec.ex1203 1 6 = 7 ∧
      firstLeafLabel LinearRecSpec.ex1203 1 7 = 10 ∧
      firstLeafLabel LinearRecSpec.ex1203 1 11 = 18 ∧
      firstLeafLabel LinearRecSpec.ex1203 1 12 = 22 ∧
      firstLeafLabel LinearRecSpec.ex1203 1 26 = 44 ∧
      firstLeafLabel LinearRecSpec.ex1203 1 27 = 49 ∧
      firstLeafLabel LinearRecSpec.ex1203 1 51 = 95 ∧
      firstLeafLabel LinearRecSpec.ex1203 1 52 = 101 := by
  let a := LinearRecSpec.ex1203
  obtain ⟨ha0, ha1, ha2, ha3, ha4, _, _⟩ := ex1203_seq_vals
  have hnc_trees :
      (finiteTree a 0).nodeCount = 1 ∧ (finiteTree a 1).nodeCount = 2 ∧
        (finiteTree a 2).nodeCount = 5 ∧ (finiteTree a 3).nodeCount = 10 := by
    have hnd := ex1203_finiteTree_counts.2
    change
      [(finiteTree a 0).nodeCount, (finiteTree a 1).nodeCount, (finiteTree a 2).nodeCount,
        (finiteTree a 3).nodeCount, (finiteTree a 4).nodeCount, (finiteTree a 5).nodeCount,
        (finiteTree a 6).nodeCount] = [1, 2, 5, 10, 24, 51, 115] at hnd
    simp only [List.cons.injEq, and_true] at hnd
    exact ⟨hnd.1, hnd.2.1, hnd.2.2.1, hnd.2.2.2.1⟩
  have hl_trees :
      finiteSubtreeLeafCount a 0 0 = 1 ∧ finiteSubtreeLeafCount a 1 1 = 1 ∧
        finiteSubtreeLeafCount a 2 2 = 3 ∧ finiteSubtreeLeafCount a 3 3 = 5 := by
    have hlv := ex1203_finiteTree_counts.1
    change
      [(finiteTree a 0).numLeaves, (finiteTree a 1).numLeaves, (finiteTree a 2).numLeaves,
        (finiteTree a 3).numLeaves, (finiteTree a 4).numLeaves, (finiteTree a 5).numLeaves,
        (finiteTree a 6).numLeaves] = [1, 1, 3, 5, 14, 27, 64] at hlv
    simp only [numLeaves_finiteTree, List.cons.injEq, and_true] at hlv
    exact ⟨hlv.1, hlv.2.1, hlv.2.2.1, hlv.2.2.2.1⟩
  have hl31 : finiteSubtreeLeafCount a 3 1 = 3 := by
    rw [finiteSubtreeLeafCount_succ a 3 0, finiteSubtreeLeafCount_zero_right, hl_trees.1,
      Nat.sub_zero, LinearRecSpec.ex1203_checks.1.2.2.1]
  have hfll_of_pred : ∀ {N : ℕ} {d : List ℕ} (hd : IsAZeckWord a d),
      2 ≤ N → zeckValueFormula a d = N - 1 →
        firstLeafLabel a 1 N = nodeCountFormula a d + (d.length + 1) := by
    intro N d hd hN2 hval
    let w : AZeckWord a := ⟨d, hd⟩
    have hrank : aZeckRank a w + 1 = N - 1 := by
      rw [aZeckRank_add_one_eq_zeckValueFormula, hval]
    have hrep : aZeckRep a (N - 1) = w :=
      aZeckRep_eq_iff.mpr (by omega)
    have hint := firstLeafLabel_int_eq_card_nodesBelow a 1 (by omega : 1 ≤ N)
    have hcard := card_nodesBelow_nthSkeletonLeaf a hN2
    dsimp only at hcard
    rw [hrep] at hcard
    dsimp only [w] at hcard
    rw [hcard] at hint
    have hs1 : ((1 : ℕ) : ℤ) - 1 = 0 := rfl
    rw [hs1, zero_mul, add_zero] at hint
    omega
  have hfll_succ_seq : ∀ {t : ℕ},
      firstLeafLabel a 1 (a.seq t + 1) = firstLeafLabel a 1 (a.seq t) + (1 + t + 1) := by
    intro t
    have hsub := firstLeafLabel_succ_sub_eq a 1 (a.one_le_seq t)
    have hmono := firstLeafLabel_mono a 1 (Nat.le_succ (a.seq t))
    have hex : ∃ i : ℤ, a.seq t = a.seq i := ⟨(t : ℤ), rfl⟩
    have hdig : (aZeckRep a (a.seq t)).digits = [1] ++ List.replicate t 0 :=
      digits_aZeckRep_seq a t
    simp only [hex, ↓reduceIte, hdig, trailingZeros_append_replicate_zero,
      trailingZeros_singleton, Nat.one_ne_zero, zero_add] at hsub
    omega
  have hfll2 : firstLeafLabel a 1 2 = 3 := firstLeafLabel_two a 1
  have hw5 : IsAZeckWord a [5] := by decide
  have hm5_0 : msdDigit [5] 0 = 5 := by rw [msdDigit_of_lt (by simp)]; rfl
  have hval5 : zeckValueFormula a [5] = 5 := by
    rw [zeckValueFormula_def]
    have hfilt : (Finset.range 1).filter (fun i ↦ msdDigit [5] i ≠ 0) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun ⟨hi, _⟩ ↦ by omega, fun h ↦ by rw [h]; exact ⟨by omega, by rw [hm5_0]; omega⟩⟩
    have hpairs : successiveNonzeroPairs [5] = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨i, j⟩ hij
      rw [mem_successiveNonzeroPairs] at hij
      have hj : j < 1 := by
        by_contra hge
        exact hij.2.2.1 (msdDigit_of_length_le (by simp; omega))
      omega
    rw [List.length_singleton, Nat.sub_self, ha0, hfilt, Finset.sum_singleton, hpairs,
      Finset.sum_empty, hm5_0, hl_trees.1]
    norm_num
  have hnf5 : nodeCountFormula a [5] = 5 := by
    rw [nodeCountFormula_def]
    have hfilt : (Finset.Icc 0 0).filter (fun i ↦ msdDigit [5] i ≠ 0) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      refine ⟨fun ⟨_, _⟩ ↦ by omega, fun h ↦ ?_⟩
      rw [h]
      exact ⟨⟨le_rfl, le_rfl⟩, by rw [hm5_0]; omega⟩
    have hpairs : successiveNonzeroPairs [5] = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨i, j⟩ hij
      rw [mem_successiveNonzeroPairs] at hij
      have hj : j < 1 := by
        by_contra hge
        exact hij.2.2.1 (msdDigit_of_length_le (by simp; omega))
      omega
    rw [List.length_singleton, Nat.sub_self, hfilt, Finset.Icc_self, Finset.sum_singleton, ha0,
      Finset.sum_singleton, hpairs, Finset.sum_empty, hm5_0, hnc_trees.1]
    norm_num
  have hfll6 : firstLeafLabel a 1 6 = 7 := by
    have h := hfll_of_pred hw5 (N := 6) (by omega) hval5
    rw [hnf5, List.length_singleton] at h
    exact h
  have hfll7 : firstLeafLabel a 1 7 = 10 := by
    have h := hfll_succ_seq (t := 1)
    rw [ha1, hfll6] at h
    exact h
  have hw10 : IsAZeckWord a [5, 0] := by decide
  have hm50_0 : msdDigit [5, 0] 0 = 0 := by rw [msdDigit_of_lt (by simp)]; rfl
  have hm50_1 : msdDigit [5, 0] 1 = 5 := by rw [msdDigit_of_lt (by simp)]; rfl
  have hval10 : zeckValueFormula a [5, 0] = 10 := by
    rw [zeckValueFormula_def]
    have hfilt : (Finset.range 2).filter (fun i ↦ msdDigit [5, 0] i ≠ 0) = {1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      refine ⟨fun ⟨hi, hnz⟩ ↦ ?_, fun h ↦ by rw [h]; exact ⟨by omega, by rw [hm50_1]; omega⟩⟩
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact absurd hm50_0 hnz
      · rfl
    have hpairs : successiveNonzeroPairs [5, 0] = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨i, j⟩ hij
      rw [mem_successiveNonzeroPairs] at hij
      have hj : j < 2 := by
        by_contra hge
        exact hij.2.2.1 (msdDigit_of_length_le (by simp; omega))
      have hi0 : i = 0 := by omega
      subst hi0
      exact hij.2.1 hm50_0
    rw [show ([5, 0] : List ℕ).length = 2 by rfl, show 2 - 1 = 1 by rfl, ha1, hfilt,
      Finset.sum_singleton, hpairs, Finset.sum_empty, hm50_1, hl_trees.2.1]
    norm_num
  have hnf10 : nodeCountFormula a [5, 0] = 15 := by
    rw [nodeCountFormula_def]
    have hfilt : (Finset.Icc 0 1).filter (fun i ↦ msdDigit [5, 0] i ≠ 0) = {1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      refine ⟨fun ⟨⟨_, hi⟩, hnz⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · exact absurd hm50_0 hnz
        · rfl
      · rw [h]
        exact ⟨⟨by omega, by omega⟩, by rw [hm50_1]; omega⟩
    have hpairs : successiveNonzeroPairs [5, 0] = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨i, j⟩ hij
      rw [mem_successiveNonzeroPairs] at hij
      have hj : j < 2 := by
        by_contra hge
        exact hij.2.2.1 (msdDigit_of_length_le (by simp; omega))
      have hi0 : i = 0 := by omega
      subst hi0
      exact hij.2.1 hm50_0
    rw [show ([5, 0] : List ℕ).length = 2 by rfl, show 2 - 1 = 1 by rfl,
      Finset.sum_Icc_succ_top (Nat.zero_le 1), Finset.Icc_self, Finset.sum_singleton,
      ha0, ha1, hfilt, Finset.sum_singleton, hpairs, Finset.sum_empty, hm50_1, hnc_trees.2.1]
    norm_num
  have hfll11 : firstLeafLabel a 1 11 = 18 := by
    have h := hfll_of_pred hw10 (N := 11) (by omega) hval10
    rw [hnf10] at h
    exact h
  have hfll12 : firstLeafLabel a 1 12 = 22 := by
    have h := hfll_succ_seq (t := 2)
    rw [ha2, hfll11] at h
    exact h
  have hw25 : IsAZeckWord a [5, 0, 2] := by decide
  have hm502_0 : msdDigit [5, 0, 2] 0 = 2 := by rw [msdDigit_of_lt (by simp)]; rfl
  have hm502_1 : msdDigit [5, 0, 2] 1 = 0 := by rw [msdDigit_of_lt (by simp)]; rfl
  have hm502_2 : msdDigit [5, 0, 2] 2 = 5 := by rw [msdDigit_of_lt (by simp)]; rfl
  have hpairs25 : successiveNonzeroPairs [5, 0, 2] = {(0, 2)} := by
    ext ⟨i, j⟩
    rw [mem_successiveNonzeroPairs, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun ⟨hij, hi_nz, hj_nz, _⟩ ↦ ?_, fun ⟨hi, hj⟩ ↦ ?_⟩
    · have hj : j < 3 := by
        by_contra hge
        exact hj_nz (msdDigit_of_length_le (by simp; omega))
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
        · exact absurd hm502_1 hj_nz
        · exact ⟨rfl, rfl⟩
      · exact absurd hm502_1 hi_nz
    · rw [hi, hj]
      refine ⟨by omega, by rw [hm502_0]; omega, by rw [hm502_2]; omega, fun q hq1 hq2 ↦ ?_⟩
      have hq : q = 1 := by omega
      rw [hq, hm502_1]
  have hval25 : zeckValueFormula a [5, 0, 2] = 25 := by
    rw [zeckValueFormula_def]
    have hfilt : (Finset.range 3).filter (fun i ↦ msdDigit [5, 0, 2] i ≠ 0) = {0, 2} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hi, hnz⟩ ↦ ?_, ?_⟩
      · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hm502_1 hnz
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨by omega, by rw [hm502_0]; omega⟩
        · exact ⟨by omega, by rw [hm502_2]; omega⟩
    rw [show ([5, 0, 2] : List ℕ).length = 3 by rfl, show 3 - 1 = 2 by rfl, ha2, hfilt,
      Finset.sum_pair (by decide), hpairs25, Finset.sum_singleton, hm502_0, hm502_2,
      hl_trees.1, hl_trees.2.2.1, finiteSubtreeLeafCount_zero_right]
    norm_num
  have hnf25 : nodeCountFormula a [5, 0, 2] = 40 := by
    rw [nodeCountFormula_def]
    have hfilt : (Finset.Icc 0 2).filter (fun i ↦ msdDigit [5, 0, 2] i ≠ 0) = {0, 2} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨⟨_, hi⟩, hnz⟩ ↦ ?_, ?_⟩
      · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hm502_1 hnz
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨⟨by omega, by omega⟩, by rw [hm502_0]; omega⟩
        · exact ⟨⟨by omega, by omega⟩, by rw [hm502_2]; omega⟩
    rw [show ([5, 0, 2] : List ℕ).length = 3 by rfl, show 3 - 1 = 2 by rfl,
      Finset.sum_Icc_succ_top (by omega : 0 ≤ 2), Finset.sum_Icc_succ_top (by omega : 0 ≤ 1),
      Finset.Icc_self, Finset.sum_singleton, ha0, ha1, ha2, hfilt, Finset.sum_pair (by decide),
      hpairs25, Finset.sum_singleton, nodeCount_finiteSpine a (by omega : 0 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton, finiteSubtreeLeafCount_zero_right, hm502_0, hm502_2,
      hnc_trees.1, hnc_trees.2.2.1]
    norm_num
  have hfll26 : firstLeafLabel a 1 26 = 44 := by
    have h := hfll_of_pred hw25 (N := 26) (by omega) hval25
    rw [hnf25] at h
    exact h
  have hfll27 : firstLeafLabel a 1 27 = 49 := by
    have h := hfll_succ_seq (t := 3)
    rw [ha3, hfll26] at h
    exact h
  have hw50 : IsAZeckWord a [5, 0, 2, 0] := by decide
  have hm5020_0 : msdDigit [5, 0, 2, 0] 0 = 0 := by rw [msdDigit_of_lt (by simp)]; rfl
  have hm5020_1 : msdDigit [5, 0, 2, 0] 1 = 2 := by rw [msdDigit_of_lt (by simp)]; rfl
  have hm5020_2 : msdDigit [5, 0, 2, 0] 2 = 0 := by rw [msdDigit_of_lt (by simp)]; rfl
  have hm5020_3 : msdDigit [5, 0, 2, 0] 3 = 5 := by rw [msdDigit_of_lt (by simp)]; rfl
  have hpairs50 : successiveNonzeroPairs [5, 0, 2, 0] = {(1, 3)} := by
    ext ⟨i, j⟩
    rw [mem_successiveNonzeroPairs, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun ⟨hij, hi_nz, hj_nz, _⟩ ↦ ?_, fun ⟨hi, hj⟩ ↦ ?_⟩
    · have hj : j < 4 := by
        by_contra hge
        exact hj_nz (msdDigit_of_length_le (by simp; omega))
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact absurd hm5020_0 hi_nz
      · rcases (by omega : j = 2 ∨ j = 3) with rfl | rfl
        · exact absurd hm5020_2 hj_nz
        · exact ⟨rfl, rfl⟩
      · exact absurd hm5020_2 hi_nz
    · rw [hi, hj]
      refine ⟨by omega, by rw [hm5020_1]; omega, by rw [hm5020_3]; omega, fun q hq1 hq2 ↦ ?_⟩
      have hq : q = 2 := by omega
      rw [hq, hm5020_2]
  have hval50 : zeckValueFormula a [5, 0, 2, 0] = 50 := by
    rw [zeckValueFormula_def]
    have hfilt : (Finset.range 4).filter (fun i ↦ msdDigit [5, 0, 2, 0] i ≠ 0) = {1, 3} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hi, hnz⟩ ↦ ?_, ?_⟩
      · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
        · exact absurd hm5020_0 hnz
        · exact Or.inl rfl
        · exact absurd hm5020_2 hnz
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨by omega, by rw [hm5020_1]; omega⟩
        · exact ⟨by omega, by rw [hm5020_3]; omega⟩
    rw [show ([5, 0, 2, 0] : List ℕ).length = 4 by rfl, show 4 - 1 = 3 by rfl, ha3, hfilt,
      Finset.sum_pair (by decide), hpairs50, Finset.sum_singleton, hm5020_1, hm5020_3,
      hl_trees.2.1, hl_trees.2.2.2, hl31]
    norm_num
  have hnf50 : nodeCountFormula a [5, 0, 2, 0] = 90 := by
    rw [nodeCountFormula_def]
    have hfilt : (Finset.Icc 0 3).filter (fun i ↦ msdDigit [5, 0, 2, 0] i ≠ 0) = {1, 3} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨⟨_, hi⟩, hnz⟩ ↦ ?_, ?_⟩
      · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
        · exact absurd hm5020_0 hnz
        · exact Or.inl rfl
        · exact absurd hm5020_2 hnz
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨⟨by omega, by omega⟩, by rw [hm5020_1]; omega⟩
        · exact ⟨⟨by omega, by omega⟩, by rw [hm5020_3]; omega⟩
    rw [show ([5, 0, 2, 0] : List ℕ).length = 4 by rfl, show 4 - 1 = 3 by rfl,
      Finset.sum_Icc_succ_top (by omega : 0 ≤ 3), Finset.sum_Icc_succ_top (by omega : 0 ≤ 2),
      Finset.sum_Icc_succ_top (by omega : 0 ≤ 1), Finset.Icc_self, Finset.sum_singleton,
      ha0, ha1, ha2, ha3, hfilt, Finset.sum_pair (by decide), hpairs50, Finset.sum_singleton,
      nodeCount_finiteSpine a (by omega : 1 ≤ 3), Finset.sum_Icc_succ_top (Nat.zero_le 1),
      Finset.Icc_self, Finset.sum_singleton, Nat.sub_zero, Nat.sub_self,
      finiteSubtreeLeafCount_zero_right, hm5020_1, hm5020_3, hl31, hnc_trees.2.1, hnc_trees.2.2.2]
    norm_num
  have hfll51 : firstLeafLabel a 1 51 = 95 := by
    have h := hfll_of_pred hw50 (N := 51) (by omega) hval50
    rw [hnf50] at h
    exact h
  have hfll52 : firstLeafLabel a 1 52 = 101 := by
    have h := hfll_succ_seq (t := 4)
    rw [ha4, hfll51] at h
    exact h
  exact ⟨hfll2, hfll6, hfll7, hfll11, hfll12, hfll26, hfll27, hfll51, hfll52⟩

/-- Counterexample witnessing the Appendix A.3 erratum (`TreeStuff.tex:1588–1603`): at `s = 1,
n = 100`, `L_{T,1}(100) = 51`, whereas the printed `s = 0` recurrence evaluates on `L_{T,1}` to
`54 ≠ 51`. -/
theorem erratum_ex1203NestedRec_counterexample :
    let C := leafCount LinearRecSpec.ex1203 1
    firstLeafLabel LinearRecSpec.ex1203 1 (LinearRecSpec.ex1203.seq 4) < 100 ∧
      C 100 = 51 ∧
      ex1203NestedRhs 0 C 100 = 54 ∧
      ex1203NestedRhs 0 C 100 ≠ C 100 := by
  intro C
  obtain ⟨hfll2, hfll6, hfll7, hfll11, hfll12, hfll26, hfll27, hfll51, hfll52⟩ :=
    ex1203_one_fll_values
  have hseq4 : LinearRecSpec.ex1203.seq (4 : ℕ) = 51 := ex1203_seq_vals.2.2.2.2.1
  have hfll50_lt : firstLeafLabel LinearRecSpec.ex1203 1 50 < 95 := by
    rw [← hfll51]
    exact firstLeafLabel_strictMono LinearRecSpec.ex1203 1 (by omega)
  have hC_interval : ∀ {N m : ℕ},
      firstLeafLabel LinearRecSpec.ex1203 1 N ≤ m →
      m < firstLeafLabel LinearRecSpec.ex1203 1 (N + 1) → C m = N := by
    intro N m hlo hhi
    have h1 := (firstLeafLabel_le_iff LinearRecSpec.ex1203 1 N m).mp hlo
    have h2 := (lt_firstLeafLabel_iff LinearRecSpec.ex1203 1 (N + 1) m).mp hhi
    change N ≤ C m at h1
    change C m < N + 1 at h2
    omega
  have hC2 : C 2 = 1 := leafCount_init LinearRecSpec.ex1203 1 (by omega) (by omega)
  have hC3 : C 3 = 2 := by
    have h := leafCount_firstLeafLabel LinearRecSpec.ex1203 1 2
    rw [hfll2] at h
    exact h
  have hC_6 : ∀ m, 7 ≤ m → m < 10 → C m = 6 := fun m hm1 hm2 ↦
    hC_interval (by rw [hfll6]; exact hm1) (by rw [hfll7]; exact hm2)
  have hC_11 : ∀ m, 18 ≤ m → m < 22 → C m = 11 := fun m hm1 hm2 ↦
    hC_interval (by rw [hfll11]; exact hm1) (by rw [hfll12]; exact hm2)
  have hC22 : C 22 = 12 := by
    have h := leafCount_firstLeafLabel LinearRecSpec.ex1203 1 12
    rw [hfll12] at h
    exact h
  have hC_26 : ∀ m, 44 ≤ m → m < 49 → C m = 26 := fun m hm1 hm2 ↦
    hC_interval (by rw [hfll26]; exact hm1) (by rw [hfll27]; exact hm2)
  have hC49 : C 49 = 27 := by
    have h := leafCount_firstLeafLabel LinearRecSpec.ex1203 1 27
    rw [hfll27] at h
    exact h
  have hC94 : C 94 = 50 := hC_interval (by omega) (by rw [hfll51]; omega)
  have hC_51 : ∀ m, 95 ≤ m → m < 101 → C m = 51 := fun m hm1 hm2 ↦
    hC_interval (by rw [hfll51]; exact hm1) (by rw [hfll52]; exact hm2)
  have hC100 : C 100 = 51 := hC_51 100 (by omega) (by omega)
  have hrhs : ex1203NestedRhs 0 C 100 = 54 := by
    rw [ex1203NestedRhs_def]
    dsimp only
    rw [Nat.sub_zero, Nat.sub_zero, hC_51 99 (by omega) (by omega),
      hC_51 98 (by omega) (by omega), hC_51 97 (by omega) (by omega),
      hC_51 96 (by omega) (by omega), hC_51 95 (by omega) (by omega), hC94,
      hC_26 47 (by omega) (by omega), hC_26 46 (by omega) (by omega),
      hC_26 45 (by omega) (by omega), hC_26 44 (by omega) (by omega),
      hC_11 19 (by omega) (by omega), hC_11 18 (by omega) (by omega),
      hC_6 8 (by omega) (by omega), hC_6 7 (by omega) (by omega),
      hC49, hC22, hC_11 21 (by omega) (by omega), hC3, hC2]
  refine ⟨?_, hC100, hrhs, by omega⟩
  change firstLeafLabel LinearRecSpec.ex1203 1 (LinearRecSpec.ex1203.seq (4 : ℕ)) < 100
  rw [hseq4, hfll51]
  omega

/-- Characteristic polynomial of `LinearRecSpec.ex1203`: `X ^ 4 - X ^ 3 - 2 * X ^ 2 - 3`. -/
theorem specCharPolyReal_ex1203 :
    specCharPolyReal LinearRecSpec.ex1203 =
      Polynomial.X ^ 4 - Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 - 3 := by
  rw [specCharPolyReal_def, Polynomial.cauchyOstrovskyPoly_def, ex1203_order]
  simp only [Finset.sum_Icc_succ_top (Nat.succ_pos _), Finset.Icc_self, Finset.sum_singleton]
  have hc1 : LinearRecSpec.ex1203.coeff 1 = 1 := rfl
  have hc2 : LinearRecSpec.ex1203.coeff 2 = 2 := rfl
  have hc3 : LinearRecSpec.ex1203.coeff 3 = 0 := rfl
  have hc4 : LinearRecSpec.ex1203.coeff 4 = 3 := rfl
  rw [hc1, hc2, hc3, hc4]
  simp only [Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, map_one, map_zero, zero_mul, add_zero,
    map_ofNat, Nat.sub_self, pow_zero, mul_one]
  ring

/-- Rigorous enclosure `2.1949 < specDomRoot LinearRecSpec.ex1203 < 2.1950`
(`TreeStuff.tex:1604`). -/
theorem specDomRoot_ex1203_bounds :
    (21949 / 10000 : ℝ) < specDomRoot LinearRecSpec.ex1203 ∧
      specDomRoot LinearRecSpec.ex1203 < (21950 / 10000 : ℝ) := by
  let a := LinearRecSpec.ex1203
  set κ := specDomRoot a
  have hnonneg : ∀ i ∈ Finset.Icc 1 a.order, (0 : ℝ) ≤ (a.coeff i : ℝ) :=
    fun _ _ ↦ Nat.cast_nonneg _
  have hpos : ∃ i ∈ Finset.Icc 1 a.order, (0 : ℝ) < (a.coeff i : ℝ) :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, a.order_pos⟩, Nat.cast_pos.mpr a.coeff_one_pos⟩
  have hκ_pos : 0 < κ := specDomRoot_pos a
  have hκ_root : (Polynomial.cauchyOstrovskyPoly a.order (fun i ↦ (a.coeff i : ℝ))).IsRoot κ :=
    isRoot_specDomRoot a
  have hiff := fun {x : ℝ} (hx0 : 0 < x) ↦
    Polynomial.eval_cauchyOstrovskyPoly_le_zero_iff hnonneg hpos hκ_pos hκ_root hx0
  have heval_low :
      (Polynomial.cauchyOstrovskyPoly a.order (fun i ↦ (a.coeff i : ℝ))).eval
          (21949 / 10000 : ℝ) < 0 := by
    change (specCharPolyReal a).eval (21949 / 10000 : ℝ) < 0
    rw [specCharPolyReal_ex1203]
    norm_num
  have heval_high :
      0 < (Polynomial.cauchyOstrovskyPoly a.order (fun i ↦ (a.coeff i : ℝ))).eval
          (21950 / 10000 : ℝ) := by
    change 0 < (specCharPolyReal a).eval (21950 / 10000 : ℝ)
    rw [specCharPolyReal_ex1203]
    norm_num
  have hle_low : (21949 / 10000 : ℝ) ≤ κ := (hiff (by norm_num)).mp heval_low.le
  have hne_low : (21949 / 10000 : ℝ) ≠ κ := fun h ↦ by
    rw [h, hκ_root.eq_zero] at heval_low
    exact lt_irrefl 0 heval_low
  have hlt_high : κ < (21950 / 10000 : ℝ) := by
    by_contra hge
    exact not_lt_of_ge ((hiff (by norm_num)).mpr (not_lt.mp hge)) heval_high
  exact ⟨lt_of_le_of_ne hle_low hne_low, hlt_high⟩

/-- Asymptotic density of `(L_{T,s}(n))` for `[1, 2, 0, 3]` is `1 - 1 / specDomRoot ex1203`. -/
theorem ex1203_leafCount_div_tendsto (s : ℕ) :
    Tendsto (fun n : ℕ ↦ (leafCount LinearRecSpec.ex1203 s n : ℝ) / n)
      atTop (nhds (1 - 1 / specDomRoot LinearRecSpec.ex1203)) :=
  leafCount_div_tendsto LinearRecSpec.ex1203 s

/-- Numerical verification `|1 - 1 / κ - 0.5444| < 1e-4` for `LinearRecSpec.ex1203`
(`TreeStuff.tex:1606`). -/
theorem ex1203_limit_approx :
    |1 - 1 / specDomRoot LinearRecSpec.ex1203 - (5444 / 10000 : ℝ)| < (1 / 10000 : ℝ) := by
  obtain ⟨hlow, hhigh⟩ := specDomRoot_ex1203_bounds
  have hinv_low : (10000 / 21950 : ℝ) < 1 / specDomRoot LinearRecSpec.ex1203 := by
    rw [show (10000 / 21950 : ℝ) = 1 / (21950 / 10000 : ℝ) by norm_num]
    exact one_div_lt_one_div_of_lt (specDomRoot_pos LinearRecSpec.ex1203) hhigh
  have hinv_high : 1 / specDomRoot LinearRecSpec.ex1203 < (10000 / 21949 : ℝ) := by
    rw [show (10000 / 21949 : ℝ) = 1 / (21949 / 10000 : ℝ) by norm_num]
    exact one_div_lt_one_div_of_lt (by norm_num) hlow
  rw [abs_lt]
  constructor <;> linarith

end Ex1203Example

end Papers.arxiv_2203_09340

end
