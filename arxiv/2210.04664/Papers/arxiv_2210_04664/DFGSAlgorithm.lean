module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxiang Guo, "Depth-First Grover Search
   Algorithm on Hybrid Quantum-Classical Computer", arXiv:2210.04664,
   https://arxiv.org/abs/2210.04664. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin

import Mathlib.Data.Nat.Bitwise

/-!
# Depth-First Grover Search (DFGS) Algorithm

This module formalizes the Depth-First Grover Search (DFGS) algorithm from Section 3.2 (Algorithm,
`main.tex:202-233`, Figure 4) and its failure-tolerant variant from Section 3.3.2
(`main.tex:278-282`) of Haoxiang Guo, *Depth-First Grover Search Algorithm on Hybrid
Quantum-Classical Computer* (`arXiv:2210.04664`).

## Main definitions

* `Papers.arxiv_2210_04664.extendPrefix`: bitwise prefix extension `(ans <<< ℓ) ||| addr`.
* `Papers.arxiv_2210_04664.subInterval`: the sub-interval of `Fin (2 ^ n)` determined by an
  `r`-bit prefix `ans`.
* `Papers.arxiv_2210_04664.dfgs`: the recursive DFGS procedure (Algorithm lines 1–18).
* `Papers.arxiv_2210_04664.IsIdealLeafSearch` and
  `Papers.arxiv_2210_04664.IsIdealPartialSearch`: ideal amplitude-interception specifications
  for the leaf Grover and internal Partial Grover subroutines.
* `Papers.arxiv_2210_04664.dfgsWithTolerance`: the modified DFGS procedure tolerating `q_k`
  empty/incorrect returns at depth `k` (Section 3.3.2).

## Main results

* `Papers.arxiv_2210_04664.extendPrefix_eq`: `(ans <<< ℓ) ||| addr = ans * 2 ^ ℓ + addr`.
* `Papers.arxiv_2210_04664.subInterval_partition` and
  `Papers.arxiv_2210_04664.card_subInterval`: exact `2 ^ ℓ`-way disjoint partition of a
  prefix sub-interval of size `2 ^ (n - r)`.
* `Papers.arxiv_2210_04664.dfgs_sound`: unconditional soundness (every returned index lies in
  the target sub-interval and satisfies `f x = true`), regardless of quantum subroutine errors.
* `Papers.arxiv_2210_04664.dfgs_complete` and `Papers.arxiv_2210_04664.dfgs_root_complete`:
  under ideal amplitude-interception Grover and Partial Grover subroutines, `dfgs` finds every
  solution in `{x : Fin (2 ^ n) | f x = true}` with zero repetitions.
* `Papers.arxiv_2210_04664.dfgsWithTolerance_sound`: unconditional soundness of the
  failure-tolerant DFGS variant.
-/

public section

namespace Papers.arxiv_2210_04664

open Finset

/-! ### Bitwise prefix extension and prefix-determined sub-intervals -/

/-- Bitwise prefix extension `ans << ℓ | address` from Algorithm lines 7 and 12
(`main.tex:212, 218`). -/
def extendPrefix (ℓ ans : ℕ) (addr : Fin (2 ^ ℓ)) : ℕ :=
  (ans <<< ℓ) ||| addr.val

/-- Arithmetic characterization of bitwise prefix extension:
`(ans <<< ℓ) ||| addr = ans * 2 ^ ℓ + addr`. -/
theorem extendPrefix_eq (ℓ ans : ℕ) (addr : Fin (2 ^ ℓ)) :
    extendPrefix ℓ ans addr = ans * 2 ^ ℓ + addr.val := by
  unfold extendPrefix
  rw [Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_mul_two_pow]
  by_cases hi : i < ℓ
  · have hge : ¬ ℓ ≤ i := Nat.not_le.mpr hi
    simp only [hge, decide_false, Bool.false_and, Bool.false_or]
    have hpow : 2 ^ ℓ = 2 ^ (ℓ - i) * 2 ^ i := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
    have hdiv : (ans * 2 ^ ℓ + addr.val) / 2 ^ i = ans * 2 ^ (ℓ - i) + addr.val / 2 ^ i := by
      have hmul : ans * 2 ^ ℓ = 2 ^ i * (ans * 2 ^ (ℓ - i)) := by
        calc ans * 2 ^ ℓ = ans * (2 ^ (ℓ - i) * 2 ^ i) := by rw [hpow]
          _ = 2 ^ i * (ans * 2 ^ (ℓ - i)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm _ (2 ^ i)]
      rw [hmul, Nat.mul_add_div hpos]
    have heven : 2 ∣ 2 ^ (ℓ - i) := by
      have h1 : ℓ - i = (ℓ - i - 1) + 1 := by omega
      rw [h1, Nat.pow_succ]
      exact Nat.dvd_mul_left 2 _
    rcases heven with ⟨k, hk⟩
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, hk, Nat.one_and_eq_mod_two]
    have hmod : (ans * (2 * k) + addr.val / 2 ^ i) % 2 = (addr.val / 2 ^ i) % 2 := by
      have : ans * (2 * k) = 2 * (ans * k) := by
        rw [← Nat.mul_assoc, Nat.mul_comm ans 2, Nat.mul_assoc]
      omega
    rw [hmod]
  · have hle : ℓ ≤ i := Nat.not_lt.mp hi
    have hzero : addr.val.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le addr.isLt (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.or_false]
    have hpow : 2 ^ i = 2 ^ ℓ * 2 ^ (i - ℓ) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hpos : 0 < 2 ^ ℓ := Nat.pow_pos (by decide)
    have hdiv : (ans * 2 ^ ℓ + addr.val) / 2 ^ i = ans / 2 ^ (i - ℓ) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm ans (2 ^ ℓ), Nat.mul_add_div hpos,
        Nat.div_eq_of_lt addr.isLt, Nat.add_zero]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

/-- The sub-interval of `Fin (2 ^ n)` whose top `r` bits equal `ans`. -/
def subInterval (n r ans : ℕ) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun x : Fin (2 ^ n) ↦ x.val / 2 ^ (n - r) = ans

/-- Membership characterization for `subInterval`. -/
@[simp]
theorem mem_subInterval (n r ans : ℕ) (x : Fin (2 ^ n)) :
    x ∈ subInterval n r ans ↔ x.val / 2 ^ (n - r) = ans := by
  simp [subInterval]

/-- At depth `r = 0` with prefix `0`, `subInterval n 0 0` is the entire database `Fin (2 ^ n)`. -/
@[simp]
theorem subInterval_root (n : ℕ) : subInterval n 0 0 = Finset.univ := by
  ext x
  simp only [mem_subInterval, Nat.sub_zero, mem_univ, iff_true]
  exact Nat.div_eq_of_lt x.isLt

/-- Distinct prefixes at the same depth determine disjoint sub-intervals. -/
theorem subInterval_disjoint {n r a b : ℕ} (hab : a ≠ b) :
    Disjoint (subInterval n r a) (subInterval n r b) := by
  rw [Finset.disjoint_left]
  intro x ha hb
  rw [mem_subInterval] at ha hb
  exact hab (ha.symm.trans hb)

/-- Each child prefix `extendPrefix ℓ ans addr` determines a subset of the parent sub-interval. -/
theorem subInterval_extendPrefix_subset {n r ℓ ans : ℕ} (hrℓ : r + ℓ ≤ n) (addr : Fin (2 ^ ℓ)) :
    subInterval n (r + ℓ) (extendPrefix ℓ ans addr) ⊆ subInterval n r ans := by
  intro x hx
  rw [mem_subInterval] at hx ⊢
  rw [extendPrefix_eq] at hx
  have hpow : 2 ^ (n - r) = 2 ^ (n - (r + ℓ)) * 2 ^ ℓ := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hpow, ← Nat.div_div_eq_div_mul, hx, Nat.mul_comm ans (2 ^ ℓ)]
  have hpos : 0 < 2 ^ ℓ := Nat.pow_pos (by decide)
  rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt addr.isLt, Nat.add_zero]

/-- **Exact `2 ^ ℓ`-way partition**: for `r + ℓ ≤ n`, `subInterval n r ans` is the disjoint union
of `subInterval n (r + ℓ) (extendPrefix ℓ ans addr)` over all `addr : Fin (2 ^ ℓ)`. -/
theorem subInterval_partition {n r ℓ ans : ℕ} (hrℓ : r + ℓ ≤ n) :
    subInterval n r ans =
      Finset.univ.biUnion fun addr : Fin (2 ^ ℓ) ↦
        subInterval n (r + ℓ) (extendPrefix ℓ ans addr) := by
  ext x
  simp only [mem_subInterval, mem_biUnion, mem_univ, true_and, extendPrefix_eq]
  have hpow : 2 ^ (n - r) = 2 ^ (n - (r + ℓ)) * 2 ^ ℓ := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hpos : 0 < 2 ^ ℓ := Nat.pow_pos (by decide)
  constructor
  · intro hx
    refine ⟨⟨(x.val / 2 ^ (n - (r + ℓ))) % 2 ^ ℓ, Nat.mod_lt _ hpos⟩, ?_⟩
    have hq : (x.val / 2 ^ (n - (r + ℓ))) / 2 ^ ℓ = ans := by
      rw [Nat.div_div_eq_div_mul, ← hpow, hx]
    have hdm := Nat.div_add_mod (x.val / 2 ^ (n - (r + ℓ))) (2 ^ ℓ)
    rw [hq, mul_comm] at hdm
    exact hdm.symm
  · rintro ⟨addr, haddr⟩
    rw [hpow, ← Nat.div_div_eq_div_mul, haddr, Nat.mul_comm ans (2 ^ ℓ), Nat.mul_add_div hpos,
      Nat.div_eq_of_lt addr.isLt, Nat.add_zero]

/-- Child sub-intervals for distinct `addr₁ ≠ addr₂` are disjoint. -/
theorem subInterval_extendPrefix_disjoint {n r ℓ ans : ℕ} {a b : Fin (2 ^ ℓ)} (hab : a ≠ b) :
    Disjoint (subInterval n (r + ℓ) (extendPrefix ℓ ans a))
      (subInterval n (r + ℓ) (extendPrefix ℓ ans b)) := by
  refine subInterval_disjoint ?_
  rw [extendPrefix_eq, extendPrefix_eq]
  intro heq
  exact hab (Fin.ext (by omega))

/-- For `r ≤ n` and `ans < 2 ^ r`, `subInterval n r ans` has cardinality exactly `2 ^ (n - r)`. -/
theorem card_subInterval {n r ans : ℕ} (hr : r ≤ n) (hans : ans < 2 ^ r) :
    (subInterval n r ans).card = 2 ^ (n - r) := by
  have hpow : 2 ^ r * 2 ^ (n - r) = 2 ^ n := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hpos : 0 < 2 ^ (n - r) := Nat.pow_pos (by decide)
  have hlt (j : Fin (2 ^ (n - r))) : ans * 2 ^ (n - r) + j.val < 2 ^ n := by
    have h1 : (ans + 1) * 2 ^ (n - r) ≤ 2 ^ r * 2 ^ (n - r) :=
      Nat.mul_le_mul_right _ hans
    have h2 : ans * 2 ^ (n - r) + j.val < (ans + 1) * 2 ^ (n - r) := by
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left j.isLt _
    exact lt_of_lt_of_le h2 (h1.trans_eq hpow)
  let emb : Fin (2 ^ (n - r)) ↪ Fin (2 ^ n) :=
    ⟨fun j ↦ ⟨ans * 2 ^ (n - r) + j.val, hlt j⟩, fun a b heq ↦ by
      have hv : ans * 2 ^ (n - r) + a.val = ans * 2 ^ (n - r) + b.val := congrArg Fin.val heq
      exact Fin.ext (by omega)⟩
  have hmap : subInterval n r ans = (Finset.univ : Finset (Fin (2 ^ (n - r)))).map emb := by
    ext x
    simp only [mem_subInterval, mem_map, mem_univ, true_and]
    constructor
    · intro hx
      refine ⟨⟨x.val % 2 ^ (n - r), Nat.mod_lt _ hpos⟩, ?_⟩
      apply Fin.ext
      have hdm := Nat.div_add_mod x.val (2 ^ (n - r))
      rw [hx, mul_comm] at hdm
      exact hdm
    · rintro ⟨j, rfl⟩
      change (ans * 2 ^ (n - r) + j.val) / 2 ^ (n - r) = ans
      rw [Nat.mul_comm ans (2 ^ (n - r)), Nat.mul_add_div hpos, Nat.div_eq_of_lt j.isLt,
        Nat.add_zero]
  rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-! ### Recursive Depth-First Grover Search (Algorithm, `main.tex:202-233`) -/

/-- Exact set of solutions of `f` inside `subInterval n r ans`. -/
def intervalSolutions {n : ℕ} (f : Fin (2 ^ n) → Bool) (r ans : ℕ) : Finset (Fin (2 ^ n)) :=
  (subInterval n r ans).filter fun x ↦ f x = true

/-- Membership characterization for `intervalSolutions`. -/
theorem mem_intervalSolutions {n : ℕ} (f : Fin (2 ^ n) → Bool) (r ans : ℕ) (x : Fin (2 ^ n)) :
    x ∈ intervalSolutions f r ans ↔ x ∈ subInterval n r ans ∧ f x = true := by
  simp [intervalSolutions]

/-- Classical leaf validation step (Algorithm line 8, `main.tex:213`): retains only candidates
inside `subInterval n r ans` that satisfy `f x = true`. -/
def validateLeaf {n : ℕ} (f : Fin (2 ^ n) → Bool) (r ans : ℕ)
    (candidates : Finset (Fin (2 ^ n))) : Finset (Fin (2 ^ n)) :=
  (candidates ∩ subInterval n r ans).filter fun x ↦ f x = true

/-- Internal `while count < p` loop of DFGS (Algorithm lines 10–16, `main.tex:216-224`),
parameterized by recursive call `recCall` and iteration budget `fuel` (`p = 2 ^ ℓ`). -/
def dfgsLoop {n ℓ : ℕ} (partialSearch : ℕ → ℕ → Finset (Fin (2 ^ n)) → Fin (2 ^ ℓ))
    (recCall : ℕ → Finset (Fin (2 ^ n)) → Finset (Fin (2 ^ n))) (r ans : ℕ) :
    ℕ → Finset (Fin (2 ^ n)) → Finset (Fin (2 ^ n)) → Finset (Fin (2 ^ n))
  | 0, _, acc => acc
  | fuel + 1, found, acc =>
    let addr := partialSearch r ans found
    let ans' := extendPrefix ℓ ans addr
    let ret := recCall ans' found
    if ret = ∅ then acc
    else dfgsLoop partialSearch recCall r ans fuel (found ∪ ret) (acc ∪ ret)

/-- Zero-fuel base equation for `dfgsLoop`. -/
@[simp]
theorem dfgsLoop_zero {n ℓ : ℕ}
    (partialSearch : ℕ → ℕ → Finset (Fin (2 ^ n)) → Fin (2 ^ ℓ))
    (recCall : ℕ → Finset (Fin (2 ^ n)) → Finset (Fin (2 ^ n)))
    (r ans : ℕ) (found acc : Finset (Fin (2 ^ n))) :
    dfgsLoop partialSearch recCall r ans 0 found acc = acc := by
  rfl

/-- Successor-fuel step equation for `dfgsLoop`. -/
@[simp]
theorem dfgsLoop_succ {n ℓ : ℕ}
    (partialSearch : ℕ → ℕ → Finset (Fin (2 ^ n)) → Fin (2 ^ ℓ))
    (recCall : ℕ → Finset (Fin (2 ^ n)) → Finset (Fin (2 ^ n)))
    (r ans fuel : ℕ) (found acc : Finset (Fin (2 ^ n))) :
    dfgsLoop partialSearch recCall r ans (fuel + 1) found acc =
      let addr := partialSearch r ans found
      let ans' := extendPrefix ℓ ans addr
      let ret := recCall ans' found
      if ret = ∅ then acc
      else dfgsLoop partialSearch recCall r ans fuel (found ∪ ret) (acc ∪ ret) := by
  rfl

/-- **Depth-First Grover Search (DFGS)** (Algorithm, `main.tex:202-230`):
given database bit-length `n`, step width `ℓ > 0` (`p = 2 ^ ℓ`), classical validator `f`,
leaf Grover subroutine `leafSearch`, and Partial Grover subroutine `partialSearch`, recursively
searches `subInterval n r ans` while threading `found` for amplitude interception. -/
def dfgs (n ℓ : ℕ) (hℓ : 0 < ℓ) (f : Fin (2 ^ n) → Bool)
    (leafSearch : ℕ → ℕ → Finset (Fin (2 ^ n)) → Finset (Fin (2 ^ n)))
    (partialSearch : ℕ → ℕ → Finset (Fin (2 ^ n)) → Fin (2 ^ ℓ))
    (r ans : ℕ) (found : Finset (Fin (2 ^ n))) : Finset (Fin (2 ^ n)) :=
  if hleaf : n - r ≤ ℓ then
    validateLeaf f r ans (leafSearch r ans found)
  else
    dfgsLoop partialSearch
      (fun ans' found' ↦ dfgs n ℓ hℓ f leafSearch partialSearch (r + ℓ) ans' found')
      r ans (2 ^ ℓ) found ∅
termination_by n - r
decreasing_by
  omega

/-- Leaf-case evaluation equation for `dfgs` when `n - r ≤ ℓ`. -/
theorem dfgs_of_le (n ℓ : ℕ) (hℓ : 0 < ℓ) (f : Fin (2 ^ n) → Bool)
    (leafSearch : ℕ → ℕ → Finset (Fin (2 ^ n)) → Finset (Fin (2 ^ n)))
    (partialSearch : ℕ → ℕ → Finset (Fin (2 ^ n)) → Fin (2 ^ ℓ))
    {r : ℕ} (hleaf : n - r ≤ ℓ) (ans : ℕ) (found : Finset (Fin (2 ^ n))) :
    dfgs n ℓ hℓ f leafSearch partialSearch r ans found =
      validateLeaf f r ans (leafSearch r ans found) := by
  conv_lhs => unfold dfgs
  split_ifs
  rfl

/-- Recursive-case evaluation equation for `dfgs` when `ℓ < n - r`. -/
theorem dfgs_of_lt (n ℓ : ℕ) (hℓ : 0 < ℓ) (f : Fin (2 ^ n) → Bool)
    (leafSearch : ℕ → ℕ → Finset (Fin (2 ^ n)) → Finset (Fin (2 ^ n)))
    (partialSearch : ℕ → ℕ → Finset (Fin (2 ^ n)) → Fin (2 ^ ℓ))
    {r : ℕ} (hlt : ℓ < n - r) (ans : ℕ) (found : Finset (Fin (2 ^ n))) :
    dfgs n ℓ hℓ f leafSearch partialSearch r ans found =
      dfgsLoop partialSearch
        (fun ans' found' ↦ dfgs n ℓ hℓ f leafSearch partialSearch (r + ℓ) ans' found')
        r ans (2 ^ ℓ) found ∅ := by
  conv_lhs => unfold dfgs
  split_ifs
  · omega
  · rfl

/-- Specification of an ideal leaf Grover search with amplitude interception (`main.tex:211`):
on a leaf sub-interval (`n - r ≤ ℓ`), returns all undiscovered solutions in the sub-interval. -/
def IsIdealLeafSearch {n ℓ : ℕ} (f : Fin (2 ^ n) → Bool)
    (leafSearch : ℕ → ℕ → Finset (Fin (2 ^ n)) → Finset (Fin (2 ^ n))) : Prop :=
  ∀ r ans found, n - r ≤ ℓ →
    leafSearch r ans found = intervalSolutions f r ans \ found

/-- Specification of an ideal Partial Grover Search with amplitude interception
(`main.tex:217`): whenever `subInterval n r ans` (`n - r > ℓ`) contains an undiscovered solution,
returns a child block `addr : Fin (2 ^ ℓ)` whose sub-interval contains an undiscovered solution. -/
def IsIdealPartialSearch {n ℓ : ℕ} (f : Fin (2 ^ n) → Bool)
    (partialSearch : ℕ → ℕ → Finset (Fin (2 ^ n)) → Fin (2 ^ ℓ)) : Prop :=
  ∀ r ans found, ℓ < n - r →
    (intervalSolutions f r ans \ found).Nonempty →
      (intervalSolutions f (r + ℓ) (extendPrefix ℓ ans (partialSearch r ans found)) \
        found).Nonempty

private lemma dfgsLoop_sound {n ℓ : ℕ}
    (partialSearch : ℕ → ℕ → Finset (Fin (2 ^ n)) → Fin (2 ^ ℓ))
    (recCall : ℕ → Finset (Fin (2 ^ n)) → Finset (Fin (2 ^ n)))
    {f : Fin (2 ^ n) → Bool} {r ans : ℕ}
    (hrec : ∀ addr found, recCall (extendPrefix ℓ ans addr) found ⊆ intervalSolutions f r ans) :
    ∀ fuel found acc, acc ⊆ intervalSolutions f r ans →
      dfgsLoop partialSearch recCall r ans fuel found acc ⊆ intervalSolutions f r ans := by
  intro fuel
  induction fuel with
  | zero =>
    intro found acc hacc
    exact hacc
  | succ fuel ih =>
    intro found acc hacc
    simp only [dfgsLoop]
    split_ifs with hempty
    · exact hacc
    · refine ih (found ∪ recCall (extendPrefix ℓ ans (partialSearch r ans found)) found)
        (acc ∪ recCall (extendPrefix ℓ ans (partialSearch r ans found)) found) ?_
      exact Finset.union_subset hacc (hrec (partialSearch r ans found) found)

/-- **Unconditional soundness of DFGS (`main.tex:213, 231`)**: for *any* leaf and partial quantum
subroutines (even faulty ones), every element returned by `dfgs` lies in `subInterval n r ans` and
satisfies `f x = true`. -/
theorem dfgs_sound (n ℓ : ℕ) (hℓ : 0 < ℓ) (f : Fin (2 ^ n) → Bool)
    (leafSearch : ℕ → ℕ → Finset (Fin (2 ^ n)) → Finset (Fin (2 ^ n)))
    (partialSearch : ℕ → ℕ → Finset (Fin (2 ^ n)) → Fin (2 ^ ℓ))
    (r ans : ℕ) (found : Finset (Fin (2 ^ n))) :
    dfgs n ℓ hℓ f leafSearch partialSearch r ans found ⊆ intervalSolutions f r ans := by
  unfold dfgs
  split_ifs with hleaf
  · intro x hx
    simp only [validateLeaf, intervalSolutions, mem_filter, mem_inter] at hx ⊢
    exact ⟨hx.1.2, hx.2⟩
  · have hrℓ : r + ℓ ≤ n := by omega
    refine dfgsLoop_sound partialSearch _ (fun addr found' ↦ ?_) (2 ^ ℓ) found ∅
      (Finset.empty_subset _)
    have hih := dfgs_sound n ℓ hℓ f leafSearch partialSearch (r + ℓ) (extendPrefix ℓ ans addr)
      found'
    refine hih.trans ?_
    intro x hx
    simp only [intervalSolutions, mem_filter] at hx ⊢
    exact ⟨subInterval_extendPrefix_subset hrℓ addr hx.1, hx.2⟩
termination_by n - r
decreasing_by
  omega

/-- Number of child blocks `addr : Fin (2 ^ ℓ)` of `(r, ans)` still containing an undiscovered
solution relative to `found`. -/
def activeChildBlocks {n ℓ : ℕ} (f : Fin (2 ^ n) → Bool) (r ans : ℕ)
    (found : Finset (Fin (2 ^ n))) : Finset (Fin (2 ^ ℓ)) :=
  Finset.univ.filter fun addr : Fin (2 ^ ℓ) ↦
    (intervalSolutions f (r + ℓ) (extendPrefix ℓ ans addr) \ found).Nonempty

private lemma activeChildBlocks_empty_iff {n ℓ : ℕ} {f : Fin (2 ^ n) → Bool} {r ans : ℕ}
    (hrℓ : r + ℓ ≤ n) (found : Finset (Fin (2 ^ n))) :
    activeChildBlocks (ℓ := ℓ) f r ans found = ∅ ↔ intervalSolutions f r ans \ found = ∅ := by
  constructor
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem] at h ⊢
    intro x hx
    rw [Finset.mem_sdiff, intervalSolutions, Finset.mem_filter, subInterval_partition hrℓ,
      Finset.mem_biUnion] at hx
    rcases hx with ⟨⟨⟨addr, _, hxaddr⟩, hfx⟩, hxf⟩
    refine h addr ?_
    rw [activeChildBlocks, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hxaddr, hfx⟩, hxf⟩⟩⟩
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem] at h ⊢
    intro addr haddr
    rw [activeChildBlocks, Finset.mem_filter] at haddr
    rcases haddr.2 with ⟨x, hx⟩
    rw [Finset.mem_sdiff, intervalSolutions, Finset.mem_filter] at hx
    refine h x ?_
    rw [Finset.mem_sdiff, intervalSolutions, Finset.mem_filter]
    exact ⟨⟨subInterval_extendPrefix_subset hrℓ addr hx.1.1, hx.1.2⟩, hx.2⟩

private lemma dfgsLoop_complete {n ℓ : ℕ} {f : Fin (2 ^ n) → Bool}
    {partialSearch : ℕ → ℕ → Finset (Fin (2 ^ n)) → Fin (2 ^ ℓ)}
    {recCall : ℕ → Finset (Fin (2 ^ n)) → Finset (Fin (2 ^ n))}
    {r ans : ℕ} (hrℓ : r + ℓ ≤ n)
    (hpart : ∀ found, (intervalSolutions f r ans \ found).Nonempty →
      (intervalSolutions f (r + ℓ) (extendPrefix ℓ ans (partialSearch r ans found)) \
        found).Nonempty)
    (hrec : ∀ addr found,
      recCall (extendPrefix ℓ ans addr) found =
        intervalSolutions f (r + ℓ) (extendPrefix ℓ ans addr) \ found) :
    ∀ fuel found acc,
      (activeChildBlocks (ℓ := ℓ) f r ans found).card ≤ fuel →
      dfgsLoop partialSearch recCall r ans fuel found acc =
        acc ∪ (intervalSolutions f r ans \ found) := by
  intro fuel
  induction fuel with
  | zero =>
    intro found acc hcard
    have hempty : activeChildBlocks (ℓ := ℓ) f r ans found = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    rw [activeChildBlocks_empty_iff hrℓ] at hempty
    simp [dfgsLoop, hempty]
  | succ fuel ih =>
    intro found acc hcard
    simp only [dfgsLoop]
    set addr := partialSearch r ans found
    set ret := recCall (extendPrefix ℓ ans addr) found
    have hret_eq : ret = intervalSolutions f (r + ℓ) (extendPrefix ℓ ans addr) \ found :=
      hrec addr found
    by_cases hne : (intervalSolutions f r ans \ found).Nonempty
    · have hret_ne : ret ≠ ∅ := by
        rw [hret_eq]
        exact (hpart found hne).ne_empty
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hret_ne]
      have hsub : activeChildBlocks (ℓ := ℓ) f r ans (found ∪ ret) ⊆
          (activeChildBlocks (ℓ := ℓ) f r ans found).erase addr := by
        intro b hb
        rw [activeChildBlocks, Finset.mem_filter] at hb
        rcases hb.2 with ⟨x, hx⟩
        rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hx
        have hba : b ≠ addr := by
          intro hba
          subst hba
          exact hx.2.2 (hret_eq ▸ Finset.mem_sdiff.mpr ⟨hx.1, hx.2.1⟩)
        rw [Finset.mem_erase, activeChildBlocks, Finset.mem_filter]
        exact ⟨hba, Finset.mem_univ _, ⟨x, Finset.mem_sdiff.mpr ⟨hx.1, hx.2.1⟩⟩⟩
      have haddr_mem : addr ∈ activeChildBlocks (ℓ := ℓ) f r ans found := by
        rw [activeChildBlocks, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hpart found hne⟩
      have hcard' : (activeChildBlocks (ℓ := ℓ) f r ans (found ∪ ret)).card ≤ fuel := by
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem haddr_mem] at hle
        omega
      rw [ih (found ∪ ret) (acc ∪ ret) hcard']
      have hret_sub : ret ⊆ intervalSolutions f r ans \ found := by
        rw [hret_eq]
        intro x hx
        rw [Finset.mem_sdiff, intervalSolutions, Finset.mem_filter] at hx ⊢
        exact ⟨⟨subInterval_extendPrefix_subset hrℓ addr hx.1.1, hx.1.2⟩, hx.2⟩
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ((hxa | hxr) | ⟨hxs, hxn⟩)
        · exact Or.inl hxa
        · exact Or.inr (Finset.mem_sdiff.mp (hret_sub hxr))
        · exact Or.inr ⟨hxs, fun hxf ↦ hxn (Or.inl hxf)⟩
      · rintro (hxa | ⟨hxs, hxf⟩)
        · exact Or.inl (Or.inl hxa)
        · by_cases hxr : x ∈ ret
          · exact Or.inl (Or.inr hxr)
          · exact Or.inr ⟨hxs, by simp [hxf, hxr]⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hret_empty : ret = ∅ := by
        rw [hret_eq]
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [Finset.mem_sdiff, intervalSolutions, Finset.mem_filter] at hx
        have hmem : x ∈ intervalSolutions f r ans \ found :=
          Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨subInterval_extendPrefix_subset hrℓ addr hx.1.1, hx.1.2⟩,
              hx.2⟩
        rw [hne] at hmem
        exact Finset.notMem_empty x hmem
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hret_empty h, hne, Finset.union_empty]

/-- **Completeness and zero-repetition theorem for DFGS (`main.tex:231-232`)**: under ideal
amplitude-interception leaf Grover and Partial Grover subroutines, `dfgs` returns the exact set
of undiscovered solutions in `subInterval n r ans`, disjoint from `found`. -/
theorem dfgs_complete (n ℓ : ℕ) (hℓ : 0 < ℓ) (f : Fin (2 ^ n) → Bool)
    (leafSearch : ℕ → ℕ → Finset (Fin (2 ^ n)) → Finset (Fin (2 ^ n)))
    (partialSearch : ℕ → ℕ → Finset (Fin (2 ^ n)) → Fin (2 ^ ℓ))
    (hleaf : IsIdealLeafSearch (ℓ := ℓ) f leafSearch)
    (hpart : IsIdealPartialSearch (ℓ := ℓ) f partialSearch)
    (r ans : ℕ) (found : Finset (Fin (2 ^ n))) :
    dfgs n ℓ hℓ f leafSearch partialSearch r ans found =
      intervalSolutions f r ans \ found := by
  unfold dfgs
  split_ifs with hcond
  · rw [hleaf r ans found hcond]
    ext x
    simp only [validateLeaf, intervalSolutions, mem_filter, mem_inter, mem_sdiff]
    constructor
    · rintro ⟨⟨⟨hx1, hx2⟩, _⟩, _⟩
      exact ⟨hx1, hx2⟩
    · rintro ⟨⟨hx1, hx2⟩, hx3⟩
      exact ⟨⟨⟨⟨hx1, hx2⟩, hx3⟩, hx1⟩, hx2⟩
  · have hrℓ : r + ℓ ≤ n := by omega
    have hgt : ℓ < n - r := by omega
    have hcard : (activeChildBlocks (ℓ := ℓ) f r ans found).card ≤ 2 ^ ℓ := by
      calc (activeChildBlocks (ℓ := ℓ) f r ans found).card
          ≤ (Finset.univ : Finset (Fin (2 ^ ℓ))).card := Finset.card_le_univ _
        _ = 2 ^ ℓ := Fintype.card_fin _
    rw [dfgsLoop_complete hrℓ (fun found' hne ↦ hpart r ans found' hgt hne)
      (fun addr found' ↦ dfgs_complete n ℓ hℓ f leafSearch partialSearch hleaf hpart
        (r + ℓ) (extendPrefix ℓ ans addr) found')
      (2 ^ ℓ) found ∅ hcard, Finset.empty_union]
termination_by n - r
decreasing_by
  omega

/-- **Root completeness of DFGS**: starting from `(r = 0, ans = 0, found = ∅)`, ideal DFGS returns
the exact set of all solutions `{x : Fin (2 ^ n) | f x = true}`. -/
theorem dfgs_root_complete (n ℓ : ℕ) (hℓ : 0 < ℓ) (f : Fin (2 ^ n) → Bool)
    (leafSearch : ℕ → ℕ → Finset (Fin (2 ^ n)) → Finset (Fin (2 ^ n)))
    (partialSearch : ℕ → ℕ → Finset (Fin (2 ^ n)) → Fin (2 ^ ℓ))
    (hleaf : IsIdealLeafSearch (ℓ := ℓ) f leafSearch)
    (hpart : IsIdealPartialSearch (ℓ := ℓ) f partialSearch) :
    dfgs n ℓ hℓ f leafSearch partialSearch 0 0 ∅ =
      Finset.univ.filter fun x : Fin (2 ^ n) ↦ f x = true := by
  rw [dfgs_complete n ℓ hℓ f leafSearch partialSearch hleaf hpart 0 0 ∅,
    Finset.sdiff_empty, intervalSolutions, subInterval_root]

/-- Under ideal subroutines, every recursive DFGS return is disjoint from the already-found set
`found` (no repetitions). -/
theorem dfgs_disjoint_found (n ℓ : ℕ) (hℓ : 0 < ℓ) (f : Fin (2 ^ n) → Bool)
    (leafSearch : ℕ → ℕ → Finset (Fin (2 ^ n)) → Finset (Fin (2 ^ n)))
    (partialSearch : ℕ → ℕ → Finset (Fin (2 ^ n)) → Fin (2 ^ ℓ))
    (hleaf : IsIdealLeafSearch (ℓ := ℓ) f leafSearch)
    (hpart : IsIdealPartialSearch (ℓ := ℓ) f partialSearch)
    (r ans : ℕ) (found : Finset (Fin (2 ^ n))) :
    Disjoint (dfgs n ℓ hℓ f leafSearch partialSearch r ans found) found := by
  rw [dfgs_complete n ℓ hℓ f leafSearch partialSearch hleaf hpart]
  exact Finset.sdiff_disjoint

/-! ### Section 3.3.2: Failure-Tolerant DFGS (`q_k` empty-return criterion) -/

/-- Modified `while` loop from Section 3.3.2 (`main.tex:278-282`) that only terminates after
observing `failLeft` empty/invalid returns (or exhausting `succLeft` successful branches),
taking an explicit trial index `attempt` so repeated partial searches may probe fresh outcomes. -/
def dfgsToleranceLoop {n ℓ : ℕ}
    (partialSearch : ℕ → ℕ → ℕ → Finset (Fin (2 ^ n)) → Fin (2 ^ ℓ))
    (recCall : ℕ → Finset (Fin (2 ^ n)) → Finset (Fin (2 ^ n))) (r ans : ℕ) :
    ℕ → ℕ → ℕ → Finset (Fin (2 ^ n)) → Finset (Fin (2 ^ n)) → Finset (Fin (2 ^ n))
  | 0, _, _, _, acc => acc
  | _, 0, _, _, acc => acc
  | succLeft + 1, failLeft + 1, attempt, found, acc =>
    let addr := partialSearch r ans attempt found
    let ans' := extendPrefix ℓ ans addr
    let ret := recCall ans' found
    if ret = ∅ then
      dfgsToleranceLoop partialSearch recCall r ans (succLeft + 1) failLeft (attempt + 1) found acc
    else
      dfgsToleranceLoop partialSearch recCall r ans succLeft (failLeft + 1) (attempt + 1)
        (found ∪ ret) (acc ∪ ret)
termination_by succLeft failLeft => succLeft + failLeft

/-- **Failure-tolerant DFGS** (Section 3.3.2, `main.tex:278-282`): uses layer-dependent failure
threshold `q (r / ℓ)` before terminating a layer's search. -/
def dfgsWithTolerance (n ℓ : ℕ) (hℓ : 0 < ℓ) (f : Fin (2 ^ n) → Bool)
    (q : ℕ → ℕ)
    (leafSearch : ℕ → ℕ → Finset (Fin (2 ^ n)) → Finset (Fin (2 ^ n)))
    (partialSearch : ℕ → ℕ → ℕ → Finset (Fin (2 ^ n)) → Fin (2 ^ ℓ))
    (r ans : ℕ) (found : Finset (Fin (2 ^ n))) : Finset (Fin (2 ^ n)) :=
  if n - r ≤ ℓ then
    validateLeaf f r ans (leafSearch r ans found)
  else
    dfgsToleranceLoop partialSearch
      (fun ans' found' ↦ dfgsWithTolerance n ℓ hℓ f q leafSearch partialSearch (r + ℓ) ans' found')
      r ans (2 ^ ℓ) (q (r / ℓ)) 0 found ∅
termination_by n - r
decreasing_by
  omega

private lemma dfgsToleranceLoop_sound {n ℓ : ℕ}
    (partialSearch : ℕ → ℕ → ℕ → Finset (Fin (2 ^ n)) → Fin (2 ^ ℓ))
    (recCall : ℕ → Finset (Fin (2 ^ n)) → Finset (Fin (2 ^ n)))
    {f : Fin (2 ^ n) → Bool} {r ans : ℕ}
    (hrec : ∀ addr found, recCall (extendPrefix ℓ ans addr) found ⊆ intervalSolutions f r ans) :
    ∀ succLeft failLeft attempt found acc, acc ⊆ intervalSolutions f r ans →
      dfgsToleranceLoop partialSearch recCall r ans succLeft failLeft attempt found acc ⊆
        intervalSolutions f r ans := by
  intro succLeft failLeft
  induction htot : succLeft + failLeft generalizing succLeft failLeft with
  | zero =>
    intro attempt found acc hacc
    cases succLeft with
    | zero =>
      unfold dfgsToleranceLoop
      exact hacc
    | succ s => omega
  | succ m ih =>
    intro attempt found acc hacc
    cases succLeft with
    | zero =>
      unfold dfgsToleranceLoop
      exact hacc
    | succ s =>
      cases failLeft with
      | zero =>
        unfold dfgsToleranceLoop
        exact hacc
      | succ fl =>
        simp only [dfgsToleranceLoop]
        split_ifs with hempty
        · exact ih (s + 1) fl (by omega) (attempt + 1) found acc hacc
        · exact ih s (fl + 1) (by omega) (attempt + 1)
            (found ∪ recCall (extendPrefix ℓ ans (partialSearch r ans attempt found)) found)
            (acc ∪ recCall (extendPrefix ℓ ans (partialSearch r ans attempt found)) found)
            (Finset.union_subset hacc (hrec (partialSearch r ans attempt found) found))

/-- **Unconditional soundness of failure-tolerant DFGS (`main.tex:278-282`)**: every returned
element lies in `subInterval n r ans` and satisfies `f x = true`. -/
theorem dfgsWithTolerance_sound (n ℓ : ℕ) (hℓ : 0 < ℓ) (f : Fin (2 ^ n) → Bool)
    (q : ℕ → ℕ)
    (leafSearch : ℕ → ℕ → Finset (Fin (2 ^ n)) → Finset (Fin (2 ^ n)))
    (partialSearch : ℕ → ℕ → ℕ → Finset (Fin (2 ^ n)) → Fin (2 ^ ℓ))
    (r ans : ℕ) (found : Finset (Fin (2 ^ n))) :
    dfgsWithTolerance n ℓ hℓ f q leafSearch partialSearch r ans found ⊆
      intervalSolutions f r ans := by
  unfold dfgsWithTolerance
  split_ifs with hleaf
  · intro x hx
    simp only [validateLeaf, intervalSolutions, mem_filter, mem_inter] at hx ⊢
    exact ⟨hx.1.2, hx.2⟩
  · have hrℓ : r + ℓ ≤ n := by omega
    refine dfgsToleranceLoop_sound partialSearch _ (fun addr found' ↦ ?_) (2 ^ ℓ) (q (r / ℓ)) 0
      found ∅ (Finset.empty_subset _)
    have hih := dfgsWithTolerance_sound n ℓ hℓ f q leafSearch partialSearch
      (r + ℓ) (extendPrefix ℓ ans addr) found'
    refine hih.trans ?_
    intro x hx
    simp only [intervalSolutions, mem_filter] at hx ⊢
    exact ⟨subInterval_extendPrefix_subset hrℓ addr hx.1, hx.2⟩
termination_by n - r
decreasing_by
  omega

/-! ### Constructive ideal oracle realization and concrete Figure 4 witness -/

/-- Constructive ideal leaf search returning all undiscovered solutions in `subInterval n r ans`. -/
def idealLeafSearch {n : ℕ} (f : Fin (2 ^ n) → Bool) (r ans : ℕ)
    (found : Finset (Fin (2 ^ n))) : Finset (Fin (2 ^ n)) :=
  intervalSolutions f r ans \ found

/-- Constructive ideal Partial Grover Search returning the first child block containing an
undiscovered solution (or `0` when none exists). -/
def idealPartialSearch {n ℓ : ℕ} (f : Fin (2 ^ n) → Bool) (r ans : ℕ)
    (found : Finset (Fin (2 ^ n))) : Fin (2 ^ ℓ) :=
  match (List.finRange (2 ^ ℓ)).find? fun addr ↦
      decide ((intervalSolutions f (r + ℓ) (extendPrefix ℓ ans addr) \ found).Nonempty) with
  | some addr => addr
  | none => ⟨0, Nat.pow_pos (by decide)⟩

/-- `idealLeafSearch` satisfies `IsIdealLeafSearch`. -/
theorem isIdealLeafSearch_ideal {n ℓ : ℕ} (f : Fin (2 ^ n) → Bool) :
    IsIdealLeafSearch (ℓ := ℓ) f (idealLeafSearch f) :=
  fun _ _ _ _ ↦ rfl

/-- `idealPartialSearch` satisfies `IsIdealPartialSearch`. -/
theorem isIdealPartialSearch_ideal {n ℓ : ℕ} (f : Fin (2 ^ n) → Bool) :
    IsIdealPartialSearch (ℓ := ℓ) f (idealPartialSearch (ℓ := ℓ) f) := by
  intro r ans found hgt hne
  have hrℓ : r + ℓ ≤ n := by omega
  unfold idealPartialSearch
  cases hfind : (List.finRange (2 ^ ℓ)).find? fun addr ↦
      decide ((intervalSolutions f (r + ℓ) (extendPrefix ℓ ans addr) \ found).Nonempty) with
  | some addr =>
    have hpred := List.find?_some hfind
    simpa using hpred
  | none =>
    exfalso
    rcases hne with ⟨x, hx⟩
    rw [Finset.mem_sdiff, intervalSolutions, Finset.mem_filter, subInterval_partition hrℓ,
      Finset.mem_biUnion] at hx
    rcases hx with ⟨⟨⟨addr, _, hxaddr⟩, hfx⟩, hxf⟩
    have hnone := List.find?_eq_none.mp hfind addr (List.mem_finRange addr)
    have hnonempty :
        (intervalSolutions f (r + ℓ) (extendPrefix ℓ ans addr) \ found).Nonempty :=
      ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hxaddr, hfx⟩, hxf⟩⟩
    simp [hnonempty] at hnone

/-- Concrete Figure 4 non-vacuity witness (`n = 4, ℓ = 2, p = 4, N = 16`) with multi-solution
database `{2, 6, 7, 13}`: `dfgs` recovers all four solutions exactly with zero repetitions. -/
theorem nonvacuity_dfgsAlgorithm :
    ∃ (f : Fin (2 ^ 4) → Bool)
      (leafSearch : ℕ → ℕ → Finset (Fin (2 ^ 4)) → Finset (Fin (2 ^ 4)))
      (partialSearch : ℕ → ℕ → Finset (Fin (2 ^ 4)) → Fin (2 ^ 2)),
      IsIdealLeafSearch (ℓ := 2) f leafSearch ∧
      IsIdealPartialSearch (ℓ := 2) f partialSearch ∧
      dfgs 4 2 (by decide) f leafSearch partialSearch 0 0 ∅ = {2, 6, 7, 13} := by
  let f : Fin (2 ^ 4) → Bool := fun x ↦ x == 2 || x == 6 || x == 7 || x == 13
  refine ⟨f, idealLeafSearch f, idealPartialSearch (ℓ := 2) f,
    isIdealLeafSearch_ideal f, isIdealPartialSearch_ideal f, ?_⟩
  rw [dfgs_root_complete 4 2 (by decide) f (idealLeafSearch f) (idealPartialSearch (ℓ := 2) f)
    (isIdealLeafSearch_ideal f) (isIdealPartialSearch_ideal f)]
  decide

end Papers.arxiv_2210_04664
