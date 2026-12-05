module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Pébay, J. Maurice Rojas, David C.
   Thompson, "Sturm's Theorem with Endpoints", arXiv:2208.07904 (v1),
   https://arxiv.org/abs/2208.07904. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Sturm.Sequence
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.SignVariations
public import TauCeti.Algebra.Polynomial.Sturm.Signs

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Sturm Sequences, Sign Alternations, and Root Multiplicities

This module formalizes the foundational definitions and basic properties from Section 1
(unnumbered Notation and the root-multiplicity terminology) of Philippe Pébay, J. Maurice Rojas,
and David C. Thompson, *"Sturm's Theorem with Endpoints"* (`arXiv:2208.07904v1`).

## Main definitions

* `Papers.arxiv_2208_07904.sturmPoly`: the recursive pseudo-remainder (Sturm) polynomials
  $p_0, p_1, p_2, \ldots$ of $f \in \mathbb{R}[X]$, with $p_0 = f$, $p_1 = f'$, and
  $p_{i+2} = -(p_i \bmod p_{i+1})$ when $p_{i+1} \neq 0$ (and $0$ once $p_{i+1} = 0$).
* `Papers.arxiv_2208_07904.sturmSequence`: the length-$(\deg f + 1)$ Sturm sequence
  $P_f = (p_0, \ldots, p_d)$ of $f \in \mathbb{R}[X]$.
* `Papers.arxiv_2208_07904.sturmEvalSequence`: the evaluated Sturm sequence
  $P_f(c) = (p_0(c), \ldots, p_d(c))$ at $c \in \mathbb{R}$.
* `Papers.arxiv_2208_07904.realSign` and `Papers.arxiv_2208_07904.signSeq`: the sign
  function $\sigma : \mathbb{R} \to \{-1, 0, 1\} \subset \mathbb{R}$ and its componentwise
  extension to real sequences.
* `Papers.arxiv_2208_07904.signAlternations`: the number of sign alternations in a real
  sequence $(s_0, \ldots, s_d)$, defined directly via zero-separated opposite-sign index pairs
  and proved equal to `List.signVariations`.
* `Papers.arxiv_2208_07904.sturmVariations`: $V_f(c)$, the number of sign alternations in
  $P_f(c)$, bridged to `TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq f f.derivative) c`.
* `Papers.arxiv_2208_07904.IsSimpleRoot`, `Papers.arxiv_2208_07904.IsMultipleRoot`, and
  `Papers.arxiv_2208_07904.halfOpenRootCount`: simple/multiple real roots and $N_f(a, b]$,
  the number of distinct real roots of $f$ in $(a, b]$.

## Source correspondence

* Notation (`main.tex:153-174`): `sturmPoly`, `sturmSequence`, `sturmEvalSequence`,
  `realSign`, `signSeq`, `signAlternations`, `sturmVariations`.
* Root definitions (`main.tex:185-198`): `IsSimpleRoot`, `IsMultipleRoot`, `halfOpenRootCount`.

## Termination convention

* In the unnumbered Notation (`main.tex:160-163`), the recurrence $p_i := q_{i+1} p_{i+1} - p_{i+2}$
  specifies $q_{i+1}$ and $-p_{i+2}$ as the quotient and remainder of dividing $p_i$ by
  $p_{i+1}$ while implicitly terminating with $p_{i+2} := 0$ once $p_{i+1} = 0$, as illustrated
  in Example 1.1 and used in Lemma 1.4(4) and Theorem 1.2(2).
-/

public section

namespace Papers.arxiv_2208_07904

open Polynomial

/-- Recursive Sturm (signed pseudo-remainder) polynomials $p_0, p_1, \ldots$ of `f : ℝ[X]`,
where $p_0 = f$, $p_1 = f'$, and $p_{i+2} = -(p_i \bmod p_{i+1})$ when $p_{i+1} \neq 0$
(terminating with $0$ once $p_{i+1} = 0$). -/
@[expose] noncomputable def sturmPoly (f : ℝ[X]) : ℕ → ℝ[X]
  | 0 => f
  | 1 => derivative f
  | i + 2 =>
    let prev := sturmPoly f (i + 1)
    if prev = 0 then 0 else -(sturmPoly f i % prev)

/-- The zeroth Sturm polynomial of `f` is `f` itself. -/
@[simp]
theorem sturmPoly_zero (f : ℝ[X]) : sturmPoly f 0 = f := rfl

/-- The first Sturm polynomial of `f` is its derivative `derivative f`. -/
@[simp]
theorem sturmPoly_one (f : ℝ[X]) : sturmPoly f 1 = derivative f := rfl

/-- Unfolding equation for `sturmPoly f (i + 2)`. -/
theorem sturmPoly_succ_succ (f : ℝ[X]) (i : ℕ) :
    sturmPoly f (i + 2) =
      if sturmPoly f (i + 1) = 0 then 0 else -(sturmPoly f i % sturmPoly f (i + 1)) := rfl

/-- When `sturmPoly f (i + 1) ≠ 0`, `sturmPoly f (i + 2)` is the negated remainder of dividing
`sturmPoly f i` by `sturmPoly f (i + 1)`. -/
theorem sturmPoly_succ_succ_of_ne_zero {f : ℝ[X]} {i : ℕ} (h : sturmPoly f (i + 1) ≠ 0) :
    sturmPoly f (i + 2) = -(sturmPoly f i % sturmPoly f (i + 1)) := by
  simp [sturmPoly_succ_succ, h]

/-- When `sturmPoly f (i + 1) = 0`, `sturmPoly f (i + 2)` is `0`. -/
@[simp]
theorem sturmPoly_succ_succ_of_eq_zero {f : ℝ[X]} {i : ℕ} (h : sturmPoly f (i + 1) = 0) :
    sturmPoly f (i + 2) = 0 := by
  simp [sturmPoly_succ_succ, h]

/-- Once a Sturm polynomial vanishes, all subsequent Sturm polynomials vanish. -/
theorem sturmPoly_eq_zero_of_ge {f : ℝ[X]} {i j : ℕ} (hi : sturmPoly f i = 0) (hij : i ≤ j) :
    sturmPoly f j = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => simpa using hi
  | succ k ih =>
    rcases i with _ | i
    · rcases k with _ | k
      · simp at hi
        simp [hi]
      · exact sturmPoly_succ_succ_of_eq_zero (ih (by omega))
    · have hk : sturmPoly f (i + k + 1) = 0 := by
        convert ih (by omega) using 2
        omega
      convert sturmPoly_succ_succ_of_eq_zero hk using 2
      omega

/-- Fundamental Euclidean division relation $p_i = q_{i+1} p_{i+1} - p_{i+2}$ whenever
$p_{i+1} \neq 0$. -/
theorem sturmPoly_div_mod_identity {f : ℝ[X]} {i : ℕ} (h : sturmPoly f (i + 1) ≠ 0) :
    sturmPoly f i =
      (sturmPoly f i / sturmPoly f (i + 1)) * sturmPoly f (i + 1) - sturmPoly f (i + 2) := by
  rw [sturmPoly_succ_succ_of_ne_zero h, sub_neg_eq_add, mul_comm]
  exact (EuclideanDomain.div_add_mod (sturmPoly f i) (sturmPoly f (i + 1))).symm

/-- Degree strictly decreases at each non-terminating step `i ≥ 1`. -/
theorem sturmPoly_natDegree_lt {f : ℝ[X]} {i : ℕ} (h : sturmPoly f (i + 2) ≠ 0) :
    (sturmPoly f (i + 2)).natDegree < (sturmPoly f (i + 1)).natDegree := by
  have h1 : sturmPoly f (i + 1) ≠ 0 := by
    intro hz
    exact h (sturmPoly_succ_succ_of_eq_zero hz)
  rw [sturmPoly_succ_succ_of_ne_zero h1] at h ⊢
  rw [natDegree_neg]
  exact natDegree_lt_natDegree (neg_ne_zero.mp h) (degree_mod_lt (sturmPoly f i) h1)

/-- Upper bound on the degree of `sturmPoly f (k + 1)` for all `k`. -/
theorem sturmPoly_natDegree_le_sub (f : ℝ[X]) (k : ℕ) (hk : sturmPoly f (k + 1) ≠ 0) :
    (sturmPoly f (k + 1)).natDegree + k ≤ (derivative f).natDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : sturmPoly f (k + 1) ≠ 0 := by
      intro hz
      exact hk (sturmPoly_succ_succ_of_eq_zero hz)
    have hlt := sturmPoly_natDegree_lt hk
    have hih := ih hk'
    change (sturmPoly f (k + 2)).natDegree + (k + 1) ≤ (derivative f).natDegree
    omega

/-- Every Sturm polynomial at index `i > f.natDegree` vanishes. -/
theorem sturmPoly_eq_zero_of_natDegree_lt (f : ℝ[X]) {i : ℕ} (hi : f.natDegree < i) :
    sturmPoly f i = 0 := by
  rcases eq_or_ne f 0 with rfl | hf
  · cases i with
    | zero => simp at hi
    | succ i =>
      cases i with
      | zero => simp
      | succ i => exact sturmPoly_eq_zero_of_ge (i := 1) (by simp) (by omega)
  · rcases eq_or_ne (derivative f) 0 with hdf | hdf
    · exact sturmPoly_eq_zero_of_ge (i := 1) hdf (by omega)
    · have hfdeg : f.natDegree ≠ 0 := by
        intro h0
        rw [eq_C_of_natDegree_eq_zero h0, derivative_C] at hdf
        exact hdf rfl
      have hdeg1 : (derivative f).natDegree < f.natDegree := natDegree_derivative_lt hfdeg
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      by_contra hne
      have hbound := sturmPoly_natDegree_le_sub f k hne
      omega

/-- Every common divisor of `f` and `derivative f` divides every `sturmPoly f i`. -/
theorem sturmPoly_dvd_of_dvd {f g : ℝ[X]} (hg0 : g ∣ f) (hg1 : g ∣ derivative f) (i : ℕ) :
    g ∣ sturmPoly f i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | _ | i
    · exact hg0
    · exact hg1
    · rw [sturmPoly_succ_succ]
      split_ifs with h1
      · exact dvd_zero g
      · exact dvd_neg.mpr ((EuclideanDomain.dvd_mod_iff (ih (i + 1) (by omega))).mpr
          (ih i (by omega)))

/-- Every `sturmPoly f i` is a polynomial linear combination of `f` and `derivative f`. -/
theorem sturmPoly_exists_linear_comb (f : ℝ[X]) (i : ℕ) :
    ∃ a b : ℝ[X], sturmPoly f i = a * f + b * derivative f := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | _ | i
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
    · obtain ⟨a0, b0, h0⟩ := ih i (by omega)
      obtain ⟨a1, b1, h1⟩ := ih (i + 1) (by omega)
      rw [sturmPoly_succ_succ]
      split_ifs with hz
      · exact ⟨0, 0, by simp⟩
      · set q := sturmPoly f i / sturmPoly f (i + 1)
        refine ⟨q * a1 - a0, q * b1 - b0, ?_⟩
        have hrem : -(sturmPoly f i % sturmPoly f (i + 1)) =
            q * sturmPoly f (i + 1) - sturmPoly f i := by
          have hd := EuclideanDomain.div_add_mod (sturmPoly f i) (sturmPoly f (i + 1))
          linear_combination -hd
        rw [hrem, h0, h1]
        ring

/-- The pseudo-remainder sequence (Sturm sequence) $P_f = (p_0, \ldots, p_d)$ of `f : ℝ[X]`,
where $d = f.\mathrm{natDegree}$. -/
@[expose] noncomputable def sturmSequence (f : ℝ[X]) : List ℝ[X] :=
  (List.range (f.natDegree + 1)).map (sturmPoly f)

/-- Unfolding lemma for `sturmSequence`. -/
theorem sturmSequence_def (f : ℝ[X]) :
    sturmSequence f = (List.range (f.natDegree + 1)).map (sturmPoly f) := rfl

/-- The length of `sturmSequence f` is `f.natDegree + 1`. -/
@[simp]
theorem length_sturmSequence (f : ℝ[X]) : (sturmSequence f).length = f.natDegree + 1 := by
  simp [sturmSequence_def]

/-- Entry `i` of `sturmSequence f` for `i ≤ f.natDegree` is `sturmPoly f i`. -/
@[simp]
theorem getElem_sturmSequence (f : ℝ[X]) (i : ℕ) (hi : i < (sturmSequence f).length) :
    (sturmSequence f)[i] = sturmPoly f i := by
  simp [sturmSequence_def]

/-- Auxiliary recursive Sturm sequence of two polynomials, terminating with `0`. -/
private noncomputable def pairSturmPoly (p q : ℝ[X]) : ℕ → ℝ[X]
  | 0 => p
  | 1 => q
  | i + 2 =>
    let prev := pairSturmPoly p q (i + 1)
    if prev = 0 then 0 else -(pairSturmPoly p q i % prev)

private theorem sturmPoly_eq_pairSturmPoly (f : ℝ[X]) (i : ℕ) :
    sturmPoly f i = pairSturmPoly f (derivative f) i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | _ | i
    · rfl
    · rfl
    · simp only [sturmPoly, pairSturmPoly, ih i (by omega), ih (i + 1) (by omega)]

private theorem pairSturmPoly_succ_succ (p q : ℝ[X]) (i : ℕ) :
    pairSturmPoly p q (i + 2) =
      if pairSturmPoly p q (i + 1) = 0 then 0
      else -(pairSturmPoly p q i % pairSturmPoly p q (i + 1)) := rfl

private theorem pairSturmPoly_shift {p q : ℝ[X]} (hq : q ≠ 0) (j : ℕ) :
    pairSturmPoly p q (j + 1) = pairSturmPoly q (-p % q) j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | _ | j
    · rfl
    · simp [pairSturmPoly, hq, neg_mod]
    · have h1 := ih (j + 1) (by omega)
      have h2 := ih j (by omega)
      change (if pairSturmPoly p q (j + 2) = 0 then 0
        else -(pairSturmPoly p q (j + 1) % pairSturmPoly p q (j + 2))) =
        (if pairSturmPoly q (-p % q) (j + 1) = 0 then 0
        else -(pairSturmPoly q (-p % q) j % pairSturmPoly q (-p % q) (j + 1)))
      by_cases h1z : pairSturmPoly q (-p % q) (j + 1) = 0
      · have h1z' : pairSturmPoly p q (j + 2) = 0 := h1.trans h1z
        simp [h1z, h1z']
      · simp [h1z, h1, h2]

private theorem sturmSeq_eq_take_pairSturmPoly :
    ∀ (n : ℕ) (p q : ℝ[X]), p ≠ 0 → q.natDegree ≤ n →
      ∃ m : ℕ, Polynomial.sturmSeq p q = (List.range m).map (pairSturmPoly p q) ∧
        ∀ k ≥ m, pairSturmPoly p q k = 0
  | 0, p, q, hp, hdeg => by
    rcases eq_or_ne q 0 with rfl | hq
    · refine ⟨1, ?_, ?_⟩
      · simp [Polynomial.sturmSeq_zero_right, hp, pairSturmPoly]
      · intro k hk
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        induction j with
        | zero => rfl
        | succ j ih => simp [pairSturmPoly_succ_succ, ih]
    · have hq0 : q.natDegree = 0 := Nat.le_zero.mp hdeg
      have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hq0
      have hc0 : q.coeff 0 ≠ 0 := by
        intro hz
        rw [hqC, hz, map_zero] at hq
        exact hq rfl
      have hdvd : q ∣ -p := by
        rw [hqC]
        exact (isUnit_C.mpr (Ne.isUnit hc0)).dvd
      have hrem : -p % q = 0 := EuclideanDomain.mod_eq_zero.mpr hdvd
      have hrem0 : p % q = 0 := EuclideanDomain.mod_eq_zero.mpr (dvd_neg.mp hdvd)
      refine ⟨2, ?_, ?_⟩
      · rw [Polynomial.sturmSeq_cons hp, hrem, Polynomial.sturmSeq_zero_right]
        simp [hq, List.range_succ, pairSturmPoly]
      · intro k hk
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        induction j with
        | zero => simp [pairSturmPoly, hq, hrem0]
        | succ j ih =>
          change (if pairSturmPoly p q (j + 2) = 0 then 0
            else -(pairSturmPoly p q (j + 1) % pairSturmPoly p q (j + 2))) = 0
          simp [ih (by omega)]
  | n + 1, p, q, hp, hdeg => by
    rcases eq_or_ne q 0 with rfl | hq
    · refine ⟨1, ?_, ?_⟩
      · simp [Polynomial.sturmSeq_zero_right, hp, pairSturmPoly]
      · intro k hk
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        induction j with
        | zero => rfl
        | succ j ih => simp [pairSturmPoly_succ_succ, ih]
    · have hrem_deg : (-p % q).natDegree ≤ n := by
        rcases eq_or_ne (-p % q) 0 with hr | hr
        · simp [hr]
        · have hlt := natDegree_lt_natDegree hr (degree_mod_lt (-p) hq)
          omega
      obtain ⟨m, hm, hzero⟩ := sturmSeq_eq_take_pairSturmPoly n q (-p % q) hq hrem_deg
      refine ⟨m + 1, ?_, ?_⟩
      · rw [Polynomial.sturmSeq_cons hp, hm, List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        apply List.map_congr_left
        intro k _
        exact (pairSturmPoly_shift hq k).symm
      · intro k hk
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [pairSturmPoly_shift hq j]
        exact hzero j (by omega)
termination_by n => n

/-- For nonzero `f`, `sturmSequence f` is `Polynomial.sturmSeq f (derivative f)` followed by
trailing zero polynomials. -/
theorem sturmSequence_eq_sturmSeq_append_replicate {f : ℝ[X]} (hf : f ≠ 0) :
    ∃ r : ℕ, sturmSequence f =
      Polynomial.sturmSeq f (derivative f) ++ List.replicate r 0 := by
  obtain ⟨m, hm, hzero⟩ :=
    sturmSeq_eq_take_pairSturmPoly (derivative f).natDegree f (derivative f) hf le_rfl
  have hm_le : m ≤ f.natDegree + 1 := by
    by_contra hlt
    have hmem : pairSturmPoly f (derivative f) (f.natDegree + 1) ∈
        Polynomial.sturmSeq f (derivative f) := by
      rw [hm]
      exact List.mem_map.mpr ⟨f.natDegree + 1, List.mem_range.mpr (by omega), rfl⟩
    have h0 := sturmPoly_eq_zero_of_natDegree_lt f (i := f.natDegree + 1) (by omega)
    rw [sturmPoly_eq_pairSturmPoly] at h0
    rw [h0] at hmem
    exact Polynomial.zero_notMem_sturmSeq f (derivative f) hmem
  refine ⟨f.natDegree + 1 - m, ?_⟩
  have hrange : List.range (f.natDegree + 1) =
      List.range m ++ (List.range (f.natDegree + 1 - m)).map (m + ·) := by
    have heq : f.natDegree + 1 = m + (f.natDegree + 1 - m) := by omega
    conv_lhs => rw [heq, List.range_add]
  rw [sturmSequence_def, hrange, List.map_append, hm]
  congr 1
  · apply List.map_congr_left
    intro k _
    exact sturmPoly_eq_pairSturmPoly f k
  · apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.length_map, List.length_range] at hk1
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate,
        sturmPoly_eq_pairSturmPoly]
      exact hzero (m + k) (by omega)

/-- The evaluated Sturm sequence $P_f(c) = (p_0(c), \ldots, p_d(c))$ at `c : ℝ`. -/
@[expose] noncomputable def sturmEvalSequence (f : ℝ[X]) (c : ℝ) : List ℝ :=
  (sturmSequence f).map (eval c)

/-- Unfolding lemma for `sturmEvalSequence`. -/
theorem sturmEvalSequence_def (f : ℝ[X]) (c : ℝ) :
    sturmEvalSequence f c = (sturmSequence f).map (eval c) := rfl

/-- The length of `sturmEvalSequence f c` is `f.natDegree + 1`. -/
@[simp]
theorem length_sturmEvalSequence (f : ℝ[X]) (c : ℝ) :
    (sturmEvalSequence f c).length = f.natDegree + 1 := by
  simp [sturmEvalSequence_def]

/-- Entry `i` of `sturmEvalSequence f c` for `i ≤ f.natDegree` is `(sturmPoly f i).eval c`. -/
@[simp]
theorem getElem_sturmEvalSequence (f : ℝ[X]) (c : ℝ) (i : ℕ)
    (hi : i < (sturmEvalSequence f c).length) :
    (sturmEvalSequence f c)[i] = (sturmPoly f i).eval c := by
  simp [sturmEvalSequence_def]

/-- The paper's sign function $\sigma : \mathbb{R} \to \{-1, 0, 1\} \subset \mathbb{R}$, mapping
positive numbers to `1`, negative numbers to `-1`, and `0` to `0`. -/
@[expose] noncomputable def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Unfolding lemma for `realSign`. -/
theorem realSign_def (x : ℝ) :
    realSign x = if 0 < x then 1 else if x < 0 then -1 else 0 := rfl

/-- `realSign x = 1` when `0 < x`. -/
@[simp]
theorem realSign_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by
  simp [realSign_def, hx]

/-- `realSign x = -1` when `x < 0`. -/
@[simp]
theorem realSign_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  simp [realSign_def, not_lt.mpr hx.le, hx]

/-- `realSign 0 = 0`. -/
@[simp]
theorem realSign_zero : realSign 0 = 0 := by
  simp [realSign_def]

/-- Negating the argument negates `realSign`. -/
@[simp]
theorem realSign_neg_arg (x : ℝ) : realSign (-x) = -realSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_neg hx, realSign_pos (neg_pos.mpr hx), neg_neg]
  · simp
  · rw [realSign_pos hx, realSign_neg (neg_lt_zero.mpr hx)]

/-- `realSign` is multiplicative. -/
theorem realSign_mul (x y : ℝ) : realSign (x * y) = realSign x * realSign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [realSign_neg hx, realSign_neg hy, realSign_pos (mul_pos_of_neg_of_neg hx hy)]
    ring
  · simp
  · rw [realSign_neg hx, realSign_pos hy, realSign_neg (mul_neg_of_neg_of_pos hx hy)]
    ring
  · simp
  · simp
  · simp
  · rw [realSign_pos hx, realSign_neg hy, realSign_neg (mul_neg_of_pos_of_neg hx hy)]
    ring
  · simp
  · rw [realSign_pos hx, realSign_pos hy, realSign_pos (mul_pos hx hy)]
    ring

/-- Connection between `realSign` and `SignType.sign`. -/
theorem realSign_eq_signType (x : ℝ) : realSign x = ((SignType.sign x : ℤ) : ℝ) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx]
  · simp
  · simp [hx]

/-- Componentwise extension $\sigma(s) = (\sigma(s_0), \ldots, \sigma(s_d))$ of `realSign` to
sequences. -/
@[expose] noncomputable def signSeq (s : List ℝ) : List ℝ :=
  s.map realSign

/-- Unfolding lemma for `signSeq`. -/
theorem signSeq_def (s : List ℝ) : signSeq s = s.map realSign := rfl

/-- `signSeq` of the empty list is empty. -/
@[simp]
theorem signSeq_nil : signSeq [] = [] := rfl

/-- `signSeq` of a cons list. -/
@[simp]
theorem signSeq_cons (x : ℝ) (s : List ℝ) : signSeq (x :: s) = realSign x :: signSeq s := rfl

/-- Index-pair condition characterizing a sign alternation at position `j` in a real list `s`:
there exists `k > 0` with `j + k < s.length`, `s[j] * s[j + k] < 0`, and `s[ℓ] = 0` for all
`j < ℓ < j + k`. -/
def HasSignAlternationAt (s : List ℝ) (j : ℕ) : Prop :=
  ∃ (hjk : j < s.length) (k : ℕ) (hk : 0 < k) (hjkl : j + k < s.length),
    s[j] * s[j + k] < 0 ∧ ∀ (ℓ : ℕ) (hℓ1 : j < ℓ) (hℓ2 : ℓ < j + k), s[ℓ] = 0

/-- The number of sign alternations in a real sequence `s`, defined directly as the cardinality
of the set of indices `j ∈ {0, ..., s.length - 1}` where `HasSignAlternationAt s j` holds. -/
noncomputable def signAlternations (s : List ℝ) : ℕ := by
  classical
  exact ((Finset.range s.length).filter (fun j => HasSignAlternationAt s j)).card

/-- Unfolding lemma for `signAlternations`. -/
theorem signAlternations_def (s : List ℝ) [DecidablePred (HasSignAlternationAt s)] :
    signAlternations s =
      ((Finset.range s.length).filter (fun j => HasSignAlternationAt s j)).card := by
  classical
  unfold signAlternations
  congr 1
  ext j
  simp

private theorem hasSignAlternationAt_zero_cons (s : List ℝ) :
    ¬HasSignAlternationAt (0 :: s) 0 := by
  rintro ⟨_, k, hk, _, hmul, _⟩
  simp at hmul

private theorem hasSignAlternationAt_cons_succ (x : ℝ) (s : List ℝ) (j : ℕ) :
    HasSignAlternationAt (x :: s) (j + 1) ↔ HasSignAlternationAt s j := by
  constructor
  · rintro ⟨hj, k, hk, hjk, hmul, hzero⟩
    simp only [List.length_cons] at hj hjk
    refine ⟨by omega, k, hk, by omega, ?_, ?_⟩
    · simpa only [Nat.add_right_comm j 1 k, List.getElem_cons_succ] using hmul
    · intro ℓ hℓ1 hℓ2
      simpa only [List.getElem_cons_succ] using hzero (ℓ + 1) (by omega) (by omega)
  · rintro ⟨hj, k, hk, hjk, hmul, hzero⟩
    refine ⟨Nat.succ_lt_succ hj, k, hk, by simp; omega, ?_, ?_⟩
    · simpa only [Nat.add_right_comm j 1 k, List.getElem_cons_succ] using hmul
    · intro ℓ hℓ1 hℓ2
      rcases ℓ with _ | ℓ
      · omega
      · simpa only [List.getElem_cons_succ] using hzero ℓ (by omega) (by omega)

private theorem signAlternations_zero_cons (s : List ℝ) :
    signAlternations (0 :: s) = signAlternations s := by
  classical
  unfold signAlternations
  have hrange : Finset.range (s.length + 1) =
      insert 0 ((Finset.range s.length).image (· + 1)) := by
    ext n
    rcases n with _ | n <;> simp
  have himg : ((Finset.range s.length).image (· + 1)).filter (HasSignAlternationAt (0 :: s)) =
      ((Finset.range s.length).filter (HasSignAlternationAt s)).image (· + 1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, halt⟩
      exact ⟨j, ⟨hj, (hasSignAlternationAt_cons_succ 0 s j).mp halt⟩, rfl⟩
    · rintro ⟨j, ⟨hj, halt⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, (hasSignAlternationAt_cons_succ 0 s j).mpr halt⟩
  simp only [List.length_cons]
  rw [hrange, Finset.filter_insert, himg]
  simp only [hasSignAlternationAt_zero_cons s, ↓reduceIte]
  exact Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h)

private theorem signAlternations_cons_zero_cons (a : ℝ) (s : List ℝ) :
    signAlternations (a :: 0 :: s) = signAlternations (a :: s) := by
  classical
  unfold signAlternations
  have h0 : HasSignAlternationAt (a :: 0 :: s) 0 ↔ HasSignAlternationAt (a :: s) 0 := by
    constructor
    · rintro ⟨_, k, hk, hjk, hmul, hzero⟩
      simp only [List.length_cons] at hjk
      rcases k with _ | _ | k
      · omega
      · simp at hmul
      · refine ⟨by simp, k + 1, by omega, by simp; omega, ?_, ?_⟩
        · simpa using hmul
        · intro ℓ hℓ1 hℓ2
          rcases ℓ with _ | ℓ
          · omega
          · exact hzero (ℓ + 2) (by omega) (by omega)
    · rintro ⟨_, k, hk, hjk, hmul, hzero⟩
      simp only [List.length_cons] at hjk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      refine ⟨by simp, k' + 1 + 1, by omega, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · simpa using hmul
      · intro ℓ hℓ1 hℓ2
        rcases ℓ with _ | _ | ℓ
        · omega
        · rfl
        · exact hzero (ℓ + 1) (by omega) (by omega)
  have h1 : ¬HasSignAlternationAt (a :: 0 :: s) 1 := by
    rw [hasSignAlternationAt_cons_succ]
    exact hasSignAlternationAt_zero_cons s
  have hrest : ∀ j, HasSignAlternationAt (a :: 0 :: s) (j + 2) ↔
      HasSignAlternationAt (a :: s) (j + 1) := by
    intro j
    rw [hasSignAlternationAt_cons_succ, hasSignAlternationAt_cons_succ,
      hasSignAlternationAt_cons_succ]
  have hsplit1 : Finset.range (s.length + 2) =
      insert 0 (insert 1 ((Finset.range s.length).image (· + 2))) := by
    ext n
    rcases n with _ | _ | n <;> simp
  have himg1 : ((Finset.range s.length).image (· + 2)).filter
      (HasSignAlternationAt (a :: 0 :: s)) =
      ((Finset.range s.length).filter
        (fun j => HasSignAlternationAt (a :: 0 :: s) (j + 2))).image (· + 2) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, halt⟩
      exact ⟨j, ⟨hj, halt⟩, rfl⟩
    · rintro ⟨j, ⟨hj, halt⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, halt⟩
  have hsplit2 : Finset.range (s.length + 1) =
      insert 0 ((Finset.range s.length).image (· + 1)) := by
    ext n
    rcases n with _ | n <;> simp
  have himg2 : ((Finset.range s.length).image (· + 1)).filter
      (HasSignAlternationAt (a :: s)) =
      ((Finset.range s.length).filter
        (fun j => HasSignAlternationAt (a :: s) (j + 1))).image (· + 1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, halt⟩
      exact ⟨j, ⟨hj, halt⟩, rfl⟩
    · rintro ⟨j, ⟨hj, halt⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, halt⟩
  simp only [List.length_cons]
  rw [hsplit1, Finset.filter_insert, Finset.filter_insert, himg1,
    hsplit2, Finset.filter_insert, himg2]
  simp only [h1, ↓reduceIte]
  have hnotmem1 : (0 : ℕ) ∉ ((Finset.range s.length).filter
      (fun j => HasSignAlternationAt (a :: 0 :: s) (j + 2))).image (· + 2) := by simp
  have hnotmem2 : (0 : ℕ) ∉ ((Finset.range s.length).filter
      (fun j => HasSignAlternationAt (a :: s) (j + 1))).image (· + 1) := by simp
  have hfilt : ((Finset.range s.length).filter
      (fun j => HasSignAlternationAt (a :: 0 :: s) (j + 2))).card =
      ((Finset.range s.length).filter
        (fun j => HasSignAlternationAt (a :: s) (j + 1))).card := by
    congr 1
    ext j
    simp [hrest j]
  by_cases h0' : HasSignAlternationAt (a :: s) 0
  · have h0'' : HasSignAlternationAt (a :: 0 :: s) 0 := h0.mpr h0'
    simp only [h0', h0'', ↓reduceIte, Finset.card_insert_of_notMem hnotmem1,
      Finset.card_insert_of_notMem hnotmem2]
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega),
      Finset.card_image_of_injective _ (fun _ _ h => by omega), hfilt]
  · have h0'' : ¬HasSignAlternationAt (a :: 0 :: s) 0 := fun h => h0' (h0.mp h)
    simp only [h0', h0'', ↓reduceIte]
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega),
      Finset.card_image_of_injective _ (fun _ _ h => by omega), hfilt]

private theorem signAlternations_cons_cons_of_ne_zero {a b : ℝ} (s : List ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    signAlternations (a :: b :: s) =
      signAlternations (b :: s) + (if SignType.sign a = SignType.sign b then 0 else 1) := by
  classical
  unfold signAlternations
  have h0 : HasSignAlternationAt (a :: b :: s) 0 ↔ SignType.sign a ≠ SignType.sign b := by
    constructor
    · rintro ⟨_, k, hk, hjk, hmul, hzero⟩
      rcases k with _ | k
      · omega
      · rcases k with _ | k
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hmul
          intro hseq
          rcases lt_trichotomy a 0 with ha' | rfl | ha' <;>
            rcases lt_trichotomy b 0 with hb' | rfl | hb'
          · exact absurd (mul_pos_of_neg_of_neg ha' hb') (not_lt.mpr hmul.le)
          · exact hb rfl
          · simp [ha', hb'] at hseq
          · exact ha rfl
          · exact ha rfl
          · exact ha rfl
          · simp [ha', hb'] at hseq
          · exact hb rfl
          · exact absurd (mul_pos ha' hb') (not_lt.mpr hmul.le)
        · have hz := hzero 1 (by omega) (by omega)
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hz
          exact absurd hz hb
    · intro hne
      refine ⟨by simp, 1, by omega, by simp, ?_, ?_⟩
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        rcases lt_trichotomy a 0 with ha' | rfl | ha' <;>
          rcases lt_trichotomy b 0 with hb' | rfl | hb'
        · simp [ha', hb'] at hne
        · exact absurd rfl hb
        · exact mul_neg_of_neg_of_pos ha' hb'
        · exact absurd rfl ha
        · exact absurd rfl ha
        · exact absurd rfl ha
        · exact mul_neg_of_pos_of_neg ha' hb'
        · exact absurd rfl hb
        · simp [ha', hb'] at hne
      · intro ℓ hℓ1 hℓ2
        omega
  have hsplit : Finset.range (s.length + 2) =
      insert 0 ((Finset.range (s.length + 1)).image (· + 1)) := by
    ext n
    rcases n with _ | n <;> simp
  have hnotmem : (0 : ℕ) ∉ ((Finset.range (s.length + 1)).filter
      (HasSignAlternationAt (b :: s))).image (· + 1) := by simp
  have himg : ((Finset.range (s.length + 1)).image (· + 1)).filter
      (HasSignAlternationAt (a :: b :: s)) =
      ((Finset.range (s.length + 1)).filter (HasSignAlternationAt (b :: s))).image (· + 1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, halt⟩
      exact ⟨j, ⟨hj, (hasSignAlternationAt_cons_succ a (b :: s) j).mp halt⟩, rfl⟩
    · rintro ⟨j, ⟨hj, halt⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, (hasSignAlternationAt_cons_succ a (b :: s) j).mpr halt⟩
  simp only [List.length_cons]
  rw [hsplit, Finset.filter_insert, himg]
  by_cases hseq : SignType.sign a = SignType.sign b
  · have h0' : ¬HasSignAlternationAt (a :: b :: s) 0 := fun h => (h0.mp h) hseq
    simp only [hseq, h0', ↓reduceIte, add_zero]
    exact Finset.card_image_of_injective _ (fun _ _ h => by omega)
  · have h0' : HasSignAlternationAt (a :: b :: s) 0 := h0.mpr hseq
    simp only [hseq, h0', ↓reduceIte, Finset.card_insert_of_notMem hnotmem]
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega)]

/-- Equivalence between the paper's index-pair sign alternation count `signAlternations` and
Mathlib's `List.signVariations`. -/
theorem signAlternations_eq_list_signVariations (s : List ℝ) :
    signAlternations s = List.signVariations s := by
  induction s using List.twoStepInduction with
  | nil =>
    classical
    simp [signAlternations]
  | singleton a =>
    classical
    have h0 : ¬HasSignAlternationAt [a] 0 := by
      rintro ⟨_, k, hk, hjk, _, _⟩
      simp at hjk
      omega
    simp [signAlternations, h0]
  | cons_cons a b s ih1 ih2 =>
    rcases eq_or_ne a 0 with rfl | ha
    · rw [signAlternations_zero_cons, List.signVariations_zero_cons]
      exact ih2 _
    · rcases eq_or_ne b 0 with rfl | hb
      · rw [signAlternations_cons_zero_cons, List.signVariations_cons_zero_cons]
        exact ih2 a
      · rw [signAlternations_cons_cons_of_ne_zero s ha hb,
          List.signVariations_cons_cons_of_ne_zero s ha hb, ih2 _]

/-- Appending trailing zeros does not change `List.signVariations`. -/
private theorem list_signVariations_append_replicate_zero (l : List ℝ) (r : ℕ) :
    List.signVariations (l ++ List.replicate r 0) = List.signVariations l := by
  induction l using List.twoStepInduction with
  | nil =>
    induction r with
    | zero => simp
    | succ r ih =>
      rw [List.nil_append, List.replicate_succ, List.signVariations_zero_cons]
      exact ih
  | singleton a =>
    simp [List.signVariations_cons_replicate_zero, List.signVariations_singleton]
  | cons_cons a b s ih1 ih2 =>
    rcases eq_or_ne a 0 with rfl | ha
    · simp only [List.cons_append, List.signVariations_zero_cons]
      exact ih2 _
    · rcases eq_or_ne b 0 with rfl | hb
      · simp only [List.cons_append, List.signVariations_cons_zero_cons]
        exact ih2 a
      · simp only [List.cons_append, List.signVariations_cons_cons_of_ne_zero _ ha hb]
        rw [← List.cons_append, ih2 b]

/-- Number of sign alternations $V_f(c)$ of the Sturm sequence of `f` evaluated at `c : ℝ`. -/
@[expose] noncomputable def sturmVariations (f : ℝ[X]) (c : ℝ) : ℕ :=
  signAlternations (sturmEvalSequence f c)

/-- Unfolding lemma for `sturmVariations`. -/
theorem sturmVariations_def (f : ℝ[X]) (c : ℝ) :
    sturmVariations f c = signAlternations (sturmEvalSequence f c) := rfl

/-- `sturmVariations f c` agrees with `TauCeti.Sturm.signVariationsAt (sturmSequence f) c`. -/
theorem sturmVariations_eq_signVariationsAt (f : ℝ[X]) (c : ℝ) :
    sturmVariations f c = TauCeti.Sturm.signVariationsAt (sturmSequence f) c := by
  rw [sturmVariations_def, signAlternations_eq_list_signVariations, sturmEvalSequence_def,
    TauCeti.Sturm.signVariationsAt_def]

/-- For nonzero `f`, `sturmVariations f c` agrees with
`TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq f (derivative f)) c`. -/
theorem sturmVariations_eq_sturmSeq {f : ℝ[X]} (hf : f ≠ 0) (c : ℝ) :
    sturmVariations f c =
      TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq f (derivative f)) c := by
  obtain ⟨r, hr⟩ := sturmSequence_eq_sturmSeq_append_replicate hf
  rw [sturmVariations_eq_signVariationsAt, hr, TauCeti.Sturm.signVariationsAt_def,
    TauCeti.Sturm.signVariationsAt_def, List.map_append, List.map_replicate, eval_zero]
  exact list_signVariations_append_replicate_zero _ r

/-- A real number `ζ` is a simple (non-degenerate) root of `f` iff `f.eval ζ = 0` and
`(derivative f).eval ζ ≠ 0`. -/
@[expose] def IsSimpleRoot (f : ℝ[X]) (ζ : ℝ) : Prop :=
  f.eval ζ = 0 ∧ (derivative f).eval ζ ≠ 0

/-- Characterization of `IsSimpleRoot`. -/
@[simp]
theorem isSimpleRoot_iff (f : ℝ[X]) (ζ : ℝ) :
    IsSimpleRoot f ζ ↔ f.eval ζ = 0 ∧ (derivative f).eval ζ ≠ 0 := Iff.rfl

/-- A real number `ζ` is a multiple (degenerate) root of `f` iff `f.eval ζ = 0` and
`(derivative f).eval ζ = 0`. -/
@[expose] def IsMultipleRoot (f : ℝ[X]) (ζ : ℝ) : Prop :=
  f.eval ζ = 0 ∧ (derivative f).eval ζ = 0

/-- Characterization of `IsMultipleRoot`. -/
@[simp]
theorem isMultipleRoot_iff (f : ℝ[X]) (ζ : ℝ) :
    IsMultipleRoot f ζ ↔ f.eval ζ = 0 ∧ (derivative f).eval ζ = 0 := Iff.rfl

/-- Every root of `f` is either simple or multiple. -/
theorem isRoot_iff_isSimpleRoot_or_isMultipleRoot (f : ℝ[X]) (ζ : ℝ) :
    f.eval ζ = 0 ↔ IsSimpleRoot f ζ ∨ IsMultipleRoot f ζ := by
  simp only [isSimpleRoot_iff, isMultipleRoot_iff]
  by_cases hd : (derivative f).eval ζ = 0 <;> simp [hd]

/-- Number $N_f(a, b]$ of distinct real roots of `f` in the half-open interval `(a, b]`. -/
@[expose] noncomputable def halfOpenRootCount (f : ℝ[X]) (a b : ℝ) : ℕ := by
  classical
  exact (f.roots.toFinset.filter (fun r => a < r ∧ r ≤ b)).card

/-- Unfolding lemma for `halfOpenRootCount`. -/
theorem halfOpenRootCount_def (f : ℝ[X]) (a b : ℝ) [DecidablePred (fun r => a < r ∧ r ≤ b)] :
    halfOpenRootCount f a b = (f.roots.toFinset.filter (fun r => a < r ∧ r ≤ b)).card := by
  classical
  unfold halfOpenRootCount
  congr 1
  ext r
  simp

/-- When `b ≤ a`, the half-open interval `(a, b]` is empty, so `halfOpenRootCount f a b = 0`. -/
theorem halfOpenRootCount_of_ge {f : ℝ[X]} {a b : ℝ} (hab : b ≤ a) :
    halfOpenRootCount f a b = 0 := by
  classical
  rw [halfOpenRootCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _ ⟨har, hrb⟩
  linarith

/-- On `(a, a] = ∅`, `halfOpenRootCount f a a = 0`. -/
@[simp]
theorem halfOpenRootCount_self (f : ℝ[X]) (a : ℝ) : halfOpenRootCount f a a = 0 :=
  halfOpenRootCount_of_ge le_rfl

/-- Additivity of `halfOpenRootCount` at an intermediate point `a ≤ c ≤ b`. -/
theorem halfOpenRootCount_split (f : ℝ[X]) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    halfOpenRootCount f a b = halfOpenRootCount f a c + halfOpenRootCount f c b := by
  classical
  rw [halfOpenRootCount_def, halfOpenRootCount_def, halfOpenRootCount_def]
  have hdisj : Disjoint (f.roots.toFinset.filter (fun r => a < r ∧ r ≤ c))
      (f.roots.toFinset.filter (fun r => c < r ∧ r ≤ b)) := by
    rw [Finset.disjoint_filter]
    intro r _ ⟨_, hrc⟩ ⟨hcr, _⟩
    linarith
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hr, har, hrb⟩
    by_cases hrc : r ≤ c
    · exact Or.inl ⟨hr, har, hrc⟩
    · exact Or.inr ⟨hr, lt_of_not_ge hrc, hrb⟩
  · rintro (⟨hr, har, hrc⟩ | ⟨hr, hcr, hrb⟩)
    · exact ⟨hr, har, hrc.trans hcb⟩
    · exact ⟨hr, hac.trans_lt hcr, hrb⟩

end Papers.arxiv_2208_07904
