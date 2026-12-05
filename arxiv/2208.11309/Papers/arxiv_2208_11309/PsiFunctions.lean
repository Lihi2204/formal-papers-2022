module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren Chunying, Wu Zijun, Xu Dachuan, Yang
   Xiaoguang, "$\frac{\rho}{1-\epsilon}$-approximate pure Nash equilibria algorithms for
   weighted congestion games and their runtimes", arXiv:2208.11309 (v1),
   https://arxiv.org/abs/2208.11309. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.CompleteSymmetric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# $\hat{\Psi}$-Functions on Real Multisets and Their Structural Inequalities

This module formalizes the degree-$k$ $\hat{\Psi}$-functions on multisets of real player weights
and proves all four parts of their algebraic and analytic properties together with the multiset
weight-insertion bound from Ren, Wu, Xu, and Yang (`arXiv:2208.11309v1`).

## Source Correspondence

- `psiFunc`, `psiFunc_map_univ_eq_sum_finsuppAntidiag` — Definition 1 (`\label{de:Ps-function}`,
  Section 2.2): $\hat{\Psi}_k(M) = k! \cdot h_k(M) = k! \sum_{\sum r_x = k} \prod_x x^{r_x}$,
  with $\hat{\Psi}_k(\emptyset) = 0$ for $k \ge 1$ and $\hat{\Psi}_0(M) = 1$.
- `sum_pow_le_psiFunc`, `psiFunc_le_factorial_mul_sum_pow`, `psiFunc_sum_pow_bounds` —
  Lemma 1a.
- `psiFunc_le_mul_psiFunc_one_pred` — Lemma 1b.
- `psiFunc_cons_le_rpow_add` — Lemma 1c.
- `psiFunc_cons_sub` — Lemma 1d.
- `psiFunc_properties` — combined four-part statement of Lemma 1.
- `psiFunc_cons_le_one_add_factorial_mul_pow` — worst-case multiset weight-insertion bound
  $\hat{\Psi}_k(M \cup \{W\}) \le (1 + k! W^k) \hat{\Psi}_k(M)$ in Appendix A.1.

## Axioms & Assumptions

All declarations in this module are proved unconditionally under standard Lean axioms.

Source discrepancies: None.
-/

public section

open scoped ENNReal
open PaperLib

namespace Papers.arxiv_2208_11309

/-! ### Complete Symmetric Polynomial Helpers on Nonnegative Multisets -/

private theorem hsymm_cons_eq_sum_range (b : ℝ) (M : Multiset ℝ) (k : ℕ) :
    Multiset.hsymm (b ::ₘ M) k =
      ∑ j ∈ Finset.range (k + 1), b ^ j * Multiset.hsymm M (k - j) := by
  rw [← Multiset.singleton_add, Multiset.hsymm_add_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Multiset.hsymm_singleton]

private theorem hsymm_nonneg (k : ℕ) :
    ∀ {M : Multiset ℝ}, (∀ x ∈ M, 0 ≤ x) → 0 ≤ Multiset.hsymm M k := by
  induction k with
  | zero =>
    intro M _
    simp [Multiset.hsymm_zero_degree]
  | succ n ihk =>
    intro M hM
    induction M using Multiset.induction_on with
    | empty => simp [Multiset.zero_hsymm]
    | cons a s ihs =>
      have ha : 0 ≤ a := hM a (Multiset.mem_cons_self a s)
      have hs : ∀ x ∈ s, 0 ≤ x := fun x hx ↦ hM x (Multiset.mem_cons_of_mem hx)
      rw [Multiset.hsymm_cons]
      exact add_nonneg (ihs hs) (mul_nonneg ha (ihk hM))

private theorem hsymm_le_add_right (k : ℕ) {M T : Multiset ℝ}
    (hM : ∀ x ∈ M, 0 ≤ x) (hT : ∀ x ∈ T, 0 ≤ x) :
    Multiset.hsymm M k ≤ Multiset.hsymm (M + T) k := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 0 ≤ a := hT a (Multiset.mem_cons_self a s)
    have hs : ∀ x ∈ s, 0 ≤ x := fun x hx ↦ hT x (Multiset.mem_cons_of_mem hx)
    rcases k with _ | n
    · simp [Multiset.hsymm_zero_degree]
    · rw [Multiset.add_cons, Multiset.hsymm_cons]
      have hcons_nonneg : ∀ x ∈ a ::ₘ (M + s), 0 ≤ x := by
        intro x hx
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · exact ha
        · rcases Multiset.mem_add.mp hx' with hxM | hxs
          · exact hM x hxM
          · exact hs x hxs
      have hmul : 0 ≤ a * Multiset.hsymm (a ::ₘ (M + s)) n :=
        mul_nonneg ha (hsymm_nonneg n hcons_nonneg)
      linarith [ih hs]

private theorem hsymm_mono_submultiset (k : ℕ) {M₁ M₂ : Multiset ℝ}
    (hsub : M₁ ≤ M₂) (hM₂ : ∀ x ∈ M₂, 0 ≤ x) :
    Multiset.hsymm M₁ k ≤ Multiset.hsymm M₂ k := by
  obtain ⟨T, rfl⟩ := Multiset.le_iff_exists_add.mp hsub
  exact hsymm_le_add_right k
    (fun x hx ↦ hM₂ x (Multiset.mem_add.mpr (Or.inl hx)))
    (fun x hx ↦ hM₂ x (Multiset.mem_add.mpr (Or.inr hx)))

private theorem sum_singleton_eq_map_val {ι : Type*}
    (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, ({f i} : Multiset ℝ) = s.val.map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, ih, Finset.insert_val_of_notMem hat,
      Multiset.map_cons, Multiset.singleton_add]

/-! ### Definition and Basic API of $\hat{\Psi}_k$ -/

/-- The degree-$k$ $\hat{\Psi}$-function on a finite multiset `M` of real weights, defined as
`k! * M.hsymm k`, where `M.hsymm k` is the $k$-th complete homogeneous symmetric sum on `M`. -/
noncomputable def psiFunc (k : ℕ) (M : Multiset ℝ) : ℝ :=
  (Nat.factorial k : ℝ) * Multiset.hsymm M k

/-- Explicit unfolding of `psiFunc` in terms of `Nat.factorial` and `Multiset.hsymm`. -/
theorem psiFunc_def (k : ℕ) (M : Multiset ℝ) :
    psiFunc k M = (Nat.factorial k : ℝ) * Multiset.hsymm M k := by
  rfl

/-- At degree `0`, `psiFunc 0 M = 1` for every multiset `M`. -/
@[simp, grind =]
theorem psiFunc_zero (M : Multiset ℝ) : psiFunc 0 M = 1 := by
  simp [psiFunc_def, Multiset.hsymm_zero_degree]

/-- Evaluation of `psiFunc k` on the empty multiset `0`. -/
@[simp]
theorem psiFunc_empty (k : ℕ) : psiFunc k 0 = if k = 0 then 1 else 0 := by
  rw [psiFunc_def, Multiset.zero_hsymm]
  split_ifs with hk
  · subst hk
    simp
  · simp

/-- For every positive degree `1 ≤ k`, `psiFunc k 0 = 0`. -/
theorem psiFunc_empty_of_pos {k : ℕ} (hk : 1 ≤ k) : psiFunc k 0 = 0 := by
  rw [psiFunc_empty, ite_eq_right_iff.mpr]
  omega

/-- At degree `1`, `psiFunc 1 M` coincides with the total multiset load `M.sum`. -/
@[simp, grind =]
theorem psiFunc_one (M : Multiset ℝ) : psiFunc 1 M = M.sum := by
  simp [psiFunc_def, Multiset.hsymm_one_degree]

/-- On a singleton multiset `{b}`, `psiFunc k {b} = k! * b ^ k`. -/
@[simp, grind =]
theorem psiFunc_singleton (k : ℕ) (b : ℝ) :
    psiFunc k {b} = (Nat.factorial k : ℝ) * b ^ k := by
  rw [psiFunc_def, Multiset.hsymm_singleton]

/-- Inserting a zero weight leaves `psiFunc k` unchanged. -/
@[simp]
theorem psiFunc_cons_zero (k : ℕ) (M : Multiset ℝ) :
    psiFunc k (0 ::ₘ M) = psiFunc k M := by
  rw [psiFunc_def, psiFunc_def, Multiset.hsymm_cons_zero]

/-- Explicit monomial sum representation of `psiFunc k` over exponent tuples summing to `k`
on an indexed family `f : ι → ℝ`. -/
theorem psiFunc_map_univ_eq_sum_finsuppAntidiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (f : ι → ℝ) :
    psiFunc k (Finset.univ.val.map f) =
      (Nat.factorial k : ℝ) *
        ∑ r ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) k, ∏ i : ι, f i ^ r i := by
  rw [psiFunc_def, ← sum_singleton_eq_map_val Finset.univ f,
    Multiset.hsymm_sum_eq_sum_finsuppAntidiag]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Multiset.hsymm_singleton]

/-! ### Nonnegativity, Positivity, and Monotonicity -/

/-- `psiFunc k M` is nonnegative whenever all elements of `M` are nonnegative. -/
theorem psiFunc_nonneg (k : ℕ) {M : Multiset ℝ} (hM : ∀ x ∈ M, 0 ≤ x) :
    0 ≤ psiFunc k M := by
  rw [psiFunc_def]
  exact mul_nonneg (Nat.cast_nonneg _) (hsymm_nonneg k hM)

/-- `psiFunc k` is monotone with respect to submultiset inclusion on nonnegative multisets. -/
theorem psiFunc_mono_submultiset (k : ℕ) {M₁ M₂ : Multiset ℝ}
    (hsub : M₁ ≤ M₂) (hM₂ : ∀ x ∈ M₂, 0 ≤ x) :
    psiFunc k M₁ ≤ psiFunc k M₂ := by
  rw [psiFunc_def, psiFunc_def]
  exact mul_le_mul_of_nonneg_left (hsymm_mono_submultiset k hsub hM₂) (Nat.cast_nonneg _)

/-- `psiFunc k (a ::ₘ M)` is monotone in the inserted nonnegative weight `a`. -/
theorem psiFunc_cons_mono_left (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {M : Multiset ℝ} (hM : ∀ x ∈ M, 0 ≤ x) :
    psiFunc k (a ::ₘ M) ≤ psiFunc k (b ::ₘ M) := by
  rw [psiFunc_def, psiFunc_def, hsymm_cons_eq_sum_range, hsymm_cons_eq_sum_range]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab j) (hsymm_nonneg (k - j) hM)

/-- Any nonnegative multiset containing an element `≥ 1` satisfies `k! ≤ psiFunc k M`. -/
theorem psiFunc_ge_factorial_of_exists_ge_one (k : ℕ) {M : Multiset ℝ}
    (hM : ∀ x ∈ M, 0 ≤ x) (h1 : ∃ x ∈ M, 1 ≤ x) :
    (Nat.factorial k : ℝ) ≤ psiFunc k M := by
  obtain ⟨x, hxM, hx1⟩ := h1
  obtain ⟨N, rfl⟩ := Multiset.exists_cons_of_mem hxM
  have h1_singleton : (Nat.factorial k : ℝ) = psiFunc k (1 ::ₘ 0) := by
    change (Nat.factorial k : ℝ) = psiFunc k {1}
    simp
  have hmono1 : psiFunc k (1 ::ₘ 0) ≤ psiFunc k (x ::ₘ 0) :=
    psiFunc_cons_mono_left k zero_le_one hx1 (by simp)
  have hmono2 : psiFunc k (x ::ₘ 0) ≤ psiFunc k (x ::ₘ N) :=
    psiFunc_mono_submultiset k (Multiset.cons_le_cons x (Multiset.zero_le N)) hM
  linarith

/-- Any nonnegative multiset containing an element `≥ 1` satisfies `1 ≤ psiFunc k M`. -/
theorem one_le_psiFunc_of_exists_ge_one (k : ℕ) {M : Multiset ℝ}
    (hM : ∀ x ∈ M, 0 ≤ x) (h1 : ∃ x ∈ M, 1 ≤ x) :
    1 ≤ psiFunc k M := by
  have hfac : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  exact hfac.trans (psiFunc_ge_factorial_of_exists_ge_one k hM h1)

/-! ### Recurrence, Load-Power Bounds, and Degree-Step Bounds -/

/-- Exact multiset insertion recurrence:
`psiFunc k (b ::ₘ M) - psiFunc k M = k * b * psiFunc (k - 1) (b ::ₘ M)` for `1 ≤ k`. -/
theorem psiFunc_cons_sub {k : ℕ} (hk : 1 ≤ k) (M : Multiset ℝ) (b : ℝ) :
    psiFunc k (b ::ₘ M) - psiFunc k M = (k : ℝ) * b * psiFunc (k - 1) (b ::ₘ M) := by
  rcases k with _ | n
  · omega
  · simp only [Nat.add_sub_cancel, psiFunc_def, Multiset.hsymm_cons, Nat.factorial_succ]
    push_cast
    ring

private theorem hsymm_le_sum_pow (k : ℕ) :
    ∀ {M : Multiset ℝ}, (∀ x ∈ M, 0 ≤ x) → Multiset.hsymm M k ≤ M.sum ^ k := by
  induction k with
  | zero =>
    intro M _
    simp [Multiset.hsymm_zero_degree]
  | succ n ihk =>
    intro M hM
    induction M using Multiset.induction_on with
    | empty => simp [Multiset.zero_hsymm]
    | cons a s ihs =>
      have ha : 0 ≤ a := hM a (Multiset.mem_cons_self a s)
      have hs : ∀ x ∈ s, 0 ≤ x := fun x hx ↦ hM x (Multiset.mem_cons_of_mem hx)
      have hs_sum : 0 ≤ s.sum := Multiset.sum_nonneg hs
      have h1 : Multiset.hsymm s (n + 1) ≤ s.sum ^ (n + 1) := ihs hs
      have h2 : Multiset.hsymm (a ::ₘ s) n ≤ (a ::ₘ s).sum ^ n := ihk hM
      have h3 : s.sum ^ n ≤ (a + s.sum) ^ n :=
        pow_le_pow_left₀ hs_sum (by linarith) n
      calc
        Multiset.hsymm (a ::ₘ s) (n + 1)
            = Multiset.hsymm s (n + 1) + a * Multiset.hsymm (a ::ₘ s) n :=
              Multiset.hsymm_cons a s n
        _ ≤ s.sum ^ (n + 1) + a * (a ::ₘ s).sum ^ n :=
            add_le_add h1 (mul_le_mul_of_nonneg_left h2 ha)
        _ = s.sum * s.sum ^ n + a * (a + s.sum) ^ n := by
            rw [pow_succ', Multiset.sum_cons]
        _ ≤ s.sum * (a + s.sum) ^ n + a * (a + s.sum) ^ n := by
            gcongr
        _ = (a ::ₘ s).sum ^ (n + 1) := by
            rw [Multiset.sum_cons, pow_succ']
            ring

/-- Lower load-power bound: `M.sum ^ k ≤ psiFunc k M` for every multiset `M` of nonnegative
reals. -/
theorem sum_pow_le_psiFunc (k : ℕ) {M : Multiset ℝ} (hM : ∀ x ∈ M, 0 ≤ x) :
    M.sum ^ k ≤ psiFunc k M := by
  induction M using Multiset.induction_on generalizing k with
  | empty =>
    rcases k with _ | n <;> simp
  | cons a s ih =>
    have ha : 0 ≤ a := hM a (Multiset.mem_cons_self a s)
    have hs : ∀ x ∈ s, 0 ≤ x := fun x hx ↦ hM x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.sum_cons, add_pow, psiFunc_def, hsymm_cons_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hchoose_le : k.choose j * (k - j).factorial ≤ k.factorial := by
      have hid := Nat.choose_mul_factorial_mul_factorial hjk
      have hjfac : 1 ≤ j.factorial := Nat.factorial_pos j
      calc
        k.choose j * (k - j).factorial
            = 1 * (k.choose j * (k - j).factorial) := (one_mul _).symm
        _ ≤ j.factorial * (k.choose j * (k - j).factorial) :=
            Nat.mul_le_mul_right _ hjfac
        _ = k.choose j * j.factorial * (k - j).factorial := by ring
        _ = k.factorial := hid
    have hchoose_real :
        (k.choose j : ℝ) * ((k - j).factorial : ℝ) ≤ (k.factorial : ℝ) := by
      exact_mod_cast hchoose_le
    have hih : s.sum ^ (k - j) ≤ ((k - j).factorial : ℝ) * Multiset.hsymm s (k - j) := by
      simpa [psiFunc_def] using ih (k - j) hs
    calc
      a ^ j * s.sum ^ (k - j) * (k.choose j : ℝ)
          ≤ a ^ j * (((k - j).factorial : ℝ) * Multiset.hsymm s (k - j)) *
              (k.choose j : ℝ) := by
            gcongr
      _ = ((k.choose j : ℝ) * ((k - j).factorial : ℝ)) *
            (a ^ j * Multiset.hsymm s (k - j)) := by ring
      _ ≤ (k.factorial : ℝ) * (a ^ j * Multiset.hsymm s (k - j)) :=
          mul_le_mul_of_nonneg_right hchoose_real
            (mul_nonneg (pow_nonneg ha j) (hsymm_nonneg (k - j) hs))

/-- Upper load-power bound: `psiFunc k M ≤ k! * M.sum ^ k` for every multiset `M` of nonnegative
reals. -/
theorem psiFunc_le_factorial_mul_sum_pow (k : ℕ) {M : Multiset ℝ} (hM : ∀ x ∈ M, 0 ≤ x) :
    psiFunc k M ≤ (Nat.factorial k : ℝ) * M.sum ^ k := by
  rw [psiFunc_def]
  exact mul_le_mul_of_nonneg_left (hsymm_le_sum_pow k hM) (Nat.cast_nonneg _)

/-- Combined two-sided load-power bounds `M.sum ^ k ≤ psiFunc k M ≤ k! * M.sum ^ k`. -/
theorem psiFunc_sum_pow_bounds (k : ℕ) {M : Multiset ℝ} (hM : ∀ x ∈ M, 0 ≤ x) :
    M.sum ^ k ≤ psiFunc k M ∧ psiFunc k M ≤ (Nat.factorial k : ℝ) * M.sum ^ k :=
  ⟨sum_pow_le_psiFunc k hM, psiFunc_le_factorial_mul_sum_pow k hM⟩

private theorem hsymm_succ_le_sum_mul_hsymm (n : ℕ) {M : Multiset ℝ}
    (hM : ∀ x ∈ M, 0 ≤ x) :
    Multiset.hsymm M (n + 1) ≤ M.sum * Multiset.hsymm M n := by
  rcases n with _ | m
  · simp [Multiset.hsymm_one_degree, Multiset.hsymm_zero_degree]
  · induction M using Multiset.induction_on with
    | empty => simp [Multiset.zero_hsymm]
    | cons a s ih =>
      have ha : 0 ≤ a := hM a (Multiset.mem_cons_self a s)
      have hs : ∀ x ∈ s, 0 ≤ x := fun x hx ↦ hM x (Multiset.mem_cons_of_mem hx)
      have hs_sum : 0 ≤ s.sum := Multiset.sum_nonneg hs
      have hsub : s ≤ a ::ₘ s := Multiset.le_cons_self s a
      have hmono : Multiset.hsymm s (m + 1) ≤ Multiset.hsymm (a ::ₘ s) (m + 1) :=
        hsymm_mono_submultiset (m + 1) hsub hM
      calc
        Multiset.hsymm (a ::ₘ s) (m + 2)
            = Multiset.hsymm s (m + 2) + a * Multiset.hsymm (a ::ₘ s) (m + 1) :=
              Multiset.hsymm_cons a s (m + 1)
        _ ≤ s.sum * Multiset.hsymm s (m + 1) + a * Multiset.hsymm (a ::ₘ s) (m + 1) := by
              gcongr
              exact ih hs
        _ ≤ s.sum * Multiset.hsymm (a ::ₘ s) (m + 1) +
              a * Multiset.hsymm (a ::ₘ s) (m + 1) := by
              gcongr
        _ = (a ::ₘ s).sum * Multiset.hsymm (a ::ₘ s) (m + 1) := by
              rw [Multiset.sum_cons]
              ring

/-- Degree-step upper bound: `psiFunc k M ≤ k * psiFunc 1 M * psiFunc (k - 1) M` for `1 ≤ k`
and any multiset `M` of nonnegative reals. -/
theorem psiFunc_le_mul_psiFunc_one_pred {k : ℕ} (hk : 1 ≤ k) {M : Multiset ℝ}
    (hM : ∀ x ∈ M, 0 ≤ x) :
    psiFunc k M ≤ (k : ℝ) * psiFunc 1 M * psiFunc (k - 1) M := by
  rcases k with _ | n
  · omega
  · rw [psiFunc_one, Nat.add_sub_cancel, psiFunc_def, psiFunc_def, Nat.factorial_succ]
    have hstep := hsymm_succ_le_sum_mul_hsymm n hM
    have hcoeff : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by positivity
    calc
      (((n + 1) * n.factorial : ℕ) : ℝ) * Multiset.hsymm M (n + 1)
          = (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)) * Multiset.hsymm M (n + 1) := by
              push_cast
              ring
      _ ≤ (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)) * (M.sum * Multiset.hsymm M n) :=
            mul_le_mul_of_nonneg_left hstep hcoeff
      _ = ((n + 1 : ℕ) : ℝ) * M.sum * ((n.factorial : ℝ) * Multiset.hsymm M n) := by ring

/-! ### Exponential-Moment Minkowski Representation and Subadditivity of $\hat{\Psi}_k^{1/k}$ -/

private theorem lintegral_ofReal_pow_expMeasure_one (n : ℕ) :
    ∫⁻ x : ℝ, (ENNReal.ofReal x) ^ n ∂ProbabilityTheory.expMeasure 1 =
      ENNReal.ofReal (Nat.factorial n : ℝ) := by
  have hpos : ∀ᵐ x ∂ProbabilityTheory.expMeasure 1, 0 ≤ x :=
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx ↦ hx.le
  have hint : MeasureTheory.Integrable (fun x : ℝ ↦ x ^ n) (ProbabilityTheory.expMeasure 1) :=
    TauCeti.Probability.integrable_pow_expMeasure zero_lt_one n
  have hnn : 0 ≤ᵐ[ProbabilityTheory.expMeasure 1] fun x : ℝ ↦ x ^ n :=
    hpos.mono fun _ hx ↦ pow_nonneg hx n
  have hae : (fun x : ℝ ↦ (ENNReal.ofReal x) ^ n) =ᵐ[ProbabilityTheory.expMeasure 1]
      fun x : ℝ ↦ ENNReal.ofReal (x ^ n) :=
    hpos.mono fun x hx ↦ (ENNReal.ofReal_pow hx n).symm
  rw [MeasureTheory.lintegral_congr_ae hae,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
    TauCeti.Probability.integral_pow_expMeasure zero_lt_one n, one_pow, div_one]

private def expProdSpace : List ℝ → Type
  | [] => Unit
  | _ :: l => ℝ × expProdSpace l

private instance instMeasurableSpaceExpProd :
    (l : List ℝ) → MeasurableSpace (expProdSpace l)
  | [] => inferInstanceAs (MeasurableSpace Unit)
  | _ :: l =>
      @Prod.instMeasurableSpace ℝ (expProdSpace l) inferInstance (instMeasurableSpaceExpProd l)

private noncomputable def expProdMeasure :
    (l : List ℝ) → MeasureTheory.Measure (expProdSpace l)
  | [] => MeasureTheory.Measure.dirac ()
  | _ :: l => (ProbabilityTheory.expMeasure 1).prod (expProdMeasure l)

private instance instIsProbabilityMeasureExpProd :
    (l : List ℝ) → MeasureTheory.IsProbabilityMeasure (expProdMeasure l)
  | [] => inferInstanceAs (MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.dirac ()))
  | _ :: l => by
      let _ : MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
        ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
      let _ : MeasureTheory.IsProbabilityMeasure (expProdMeasure l) :=
        instIsProbabilityMeasureExpProd l
      exact inferInstanceAs
        (MeasureTheory.IsProbabilityMeasure
          ((ProbabilityTheory.expMeasure 1).prod (expProdMeasure l)))

private noncomputable def expLinearForm : (l : List ℝ) → expProdSpace l → ℝ≥0∞
  | [], _ => 0
  | a :: l, p => ENNReal.ofReal a * ENNReal.ofReal p.1 + expLinearForm l p.2

private theorem measurable_expLinearForm :
    (l : List ℝ) → Measurable (expLinearForm l)
  | [] => measurable_const
  | _ :: l =>
      (measurable_const.mul (ENNReal.measurable_ofReal.comp measurable_fst)).add
        ((measurable_expLinearForm l).comp measurable_snd)

private theorem lintegral_finset_sum_aux {α ι : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (s : Finset ι) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    rw [MeasureTheory.lintegral_add_left (hf a (Finset.mem_insert_self a t)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private theorem lintegral_pow_expLinearForm (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x) (m : ℕ) :
    ∫⁻ ω, (expLinearForm l ω) ^ m ∂expProdMeasure l =
      ENNReal.ofReal (psiFunc m (Multiset.ofList l)) := by
  induction l generalizing m with
  | nil =>
    change (∫⁻ _ : Unit, (0 : ℝ≥0∞) ^ m ∂MeasureTheory.Measure.dirac ()) =
      ENNReal.ofReal (psiFunc m 0)
    rw [MeasureTheory.lintegral_dirac]
    rcases m with _ | n <;> simp
  | cons a l ih =>
    have ha : 0 ≤ a := hl a List.mem_cons_self
    have hl' : ∀ x ∈ l, 0 ≤ x := fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
    have hmeas_l : Measurable (expLinearForm l) := measurable_expLinearForm l
    have hexpand : ∀ p : ℝ × expProdSpace l,
        (expLinearForm (a :: l) p) ^ m =
          ∑ j ∈ Finset.range (m + 1),
            ((m.choose j : ℝ≥0∞) * (ENNReal.ofReal a) ^ j * (ENNReal.ofReal p.1) ^ j) *
              (expLinearForm l p.2) ^ (m - j) := by
      intro p
      simp only [expLinearForm, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow]
      ring
    change (∫⁻ p : ℝ × expProdSpace l, (expLinearForm (a :: l) p) ^ m ∂
      (ProbabilityTheory.expMeasure 1).prod (expProdMeasure l)) = _
    simp_rw [hexpand]
    rw [lintegral_finset_sum_aux _ (Finset.range (m + 1))
      (f := fun j (p : ℝ × expProdSpace l) ↦
        ((m.choose j : ℝ≥0∞) * (ENNReal.ofReal a) ^ j * (ENNReal.ofReal p.1) ^ j) *
          (expLinearForm l p.2) ^ (m - j))
      fun j _ ↦
        (((measurable_const.mul ((ENNReal.measurable_ofReal.pow_const j).comp measurable_fst)).mul
          ((hmeas_l.pow_const (m - j)).comp measurable_snd)))]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        (∫⁻ p : ℝ × expProdSpace l,
            ((m.choose j : ℝ≥0∞) * (ENNReal.ofReal a) ^ j * (ENNReal.ofReal p.1) ^ j) *
              (expLinearForm l p.2) ^ (m - j) ∂
            (ProbabilityTheory.expMeasure 1).prod (expProdMeasure l)) =
          ENNReal.ofReal
            ((m.factorial : ℝ) * (a ^ j * Multiset.hsymm (Multiset.ofList l) (m - j))) := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hf_meas : Measurable fun x : ℝ ↦
          (m.choose j : ℝ≥0∞) * (ENNReal.ofReal a) ^ j * (ENNReal.ofReal x) ^ j :=
        measurable_const.mul (ENNReal.measurable_ofReal.pow_const j)
      have hg_meas : Measurable fun y : expProdSpace l ↦ (expLinearForm l y) ^ (m - j) :=
        hmeas_l.pow_const (m - j)
      have hprod := MeasureTheory.lintegral_prod_mul (μ := ProbabilityTheory.expMeasure 1)
        (ν := expProdMeasure l) hf_meas.aemeasurable hg_meas.aemeasurable
      rw [hprod,
        MeasureTheory.lintegral_const_mul _ (ENNReal.measurable_ofReal.pow_const j),
        lintegral_ofReal_pow_expMeasure_one j, ih hl' (m - j)]
      have hs_nn : 0 ≤ Multiset.hsymm (Multiset.ofList l) (m - j) :=
        hsymm_nonneg (m - j) (fun x hx ↦ hl' x (Multiset.mem_coe.mp hx))
      have hpsi_nn : 0 ≤ psiFunc (m - j) (Multiset.ofList l) :=
        psiFunc_nonneg (m - j) (fun x hx ↦ hl' x (Multiset.mem_coe.mp hx))
      rw [← ENNReal.ofReal_natCast (m.choose j), ← ENNReal.ofReal_pow ha j,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hfac_id : (m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) =
          (m.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
      rw [psiFunc_def]
      calc
        (m.choose j : ℝ) * a ^ j * (j.factorial : ℝ) *
            (((m - j).factorial : ℝ) * Multiset.hsymm (Multiset.ofList l) (m - j))
            = ((m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ)) *
                (a ^ j * Multiset.hsymm (Multiset.ofList l) (m - j)) := by ring
        _ = (m.factorial : ℝ) * (a ^ j * Multiset.hsymm (Multiset.ofList l) (m - j)) := by
            rw [hfac_id]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg]
    · congr 1
      rw [← Finset.mul_sum, ← hsymm_cons_eq_sum_range, ← Multiset.cons_coe, ← psiFunc_def]
    · intro j _
      exact mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg ha j)
          (hsymm_nonneg (m - j) (fun x hx ↦ hl' x (Multiset.mem_coe.mp hx))))

/-- Subadditivity of `psiFunc k · ^ (1 / k)` under multiset element insertion:
`psiFunc k (b ::ₘ M) ≤ (psiFunc k {b} ^ (1 / k) + psiFunc k M ^ (1 / k)) ^ k` for `1 ≤ k`,
`0 ≤ b`, and nonnegative `M`. -/
theorem psiFunc_cons_le_rpow_add {k : ℕ} (hk : 1 ≤ k) {M : Multiset ℝ}
    (hM : ∀ x ∈ M, 0 ≤ x) {b : ℝ} (hb : 0 ≤ b) :
    psiFunc k (b ::ₘ M) ≤
      (psiFunc k {b} ^ ((1 : ℝ) / (k : ℝ)) + psiFunc k M ^ ((1 : ℝ) / (k : ℝ))) ^ k := by
  let l : List ℝ := M.toList
  have hl_coe : (Multiset.ofList l) = M := Multiset.coe_toList M
  have hl_nn : ∀ x ∈ l, 0 ≤ x := fun x hx ↦ hM x (hl_coe ▸ Multiset.mem_coe.mpr hx)
  have hbl_nn : ∀ x ∈ b :: l, 0 ≤ x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxl
    · exact hb
    · exact hl_nn x hxl
  let f : expProdSpace (b :: l) → ℝ≥0∞ := fun p ↦ ENNReal.ofReal b * ENNReal.ofReal p.1
  let g : expProdSpace (b :: l) → ℝ≥0∞ := fun p ↦ expLinearForm l p.2
  have hf_meas : Measurable f :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp measurable_fst)
  have hg_meas : Measurable g := (measurable_expLinearForm l).comp measurable_snd
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hinv_nn : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  have hmink := ENNReal.lintegral_Lp_add_le (μ := expProdMeasure (b :: l))
    hf_meas.aemeasurable hg_meas.aemeasurable hk1
  have hfg_int : (∫⁻ p, (f + g) p ^ (k : ℝ) ∂expProdMeasure (b :: l)) =
      ENNReal.ofReal (psiFunc k (b ::ₘ M)) := by
    have hfg_eq : ∀ p, (f + g) p ^ (k : ℝ) = (expLinearForm (b :: l) p) ^ k := by
      intro p
      rw [Pi.add_apply, ENNReal.rpow_natCast]
      rfl
    simp_rw [hfg_eq]
    rw [lintegral_pow_expLinearForm (b :: l) hbl_nn k, ← Multiset.cons_coe, hl_coe]
  have hf_int : (∫⁻ p, f p ^ (k : ℝ) ∂expProdMeasure (b :: l)) =
      ENNReal.ofReal (psiFunc k {b}) := by
    have hf_eq : ∀ p : ℝ × expProdSpace l,
        f p ^ (k : ℝ) = ((ENNReal.ofReal b) ^ k * (ENNReal.ofReal p.1) ^ k) * 1 := by
      intro p
      rw [ENNReal.rpow_natCast, mul_pow, mul_one]
    change (∫⁻ p : ℝ × expProdSpace l, f p ^ (k : ℝ) ∂
      (ProbabilityTheory.expMeasure 1).prod (expProdMeasure l)) = _
    simp_rw [hf_eq]
    have hprod := MeasureTheory.lintegral_prod_mul (μ := ProbabilityTheory.expMeasure 1)
      (ν := expProdMeasure l)
      (f := fun x : ℝ ↦ (ENNReal.ofReal b) ^ k * (ENNReal.ofReal x) ^ k)
      (g := fun _ : expProdSpace l ↦ (1 : ℝ≥0∞))
      (measurable_const.mul (ENNReal.measurable_ofReal.pow_const k)).aemeasurable
      measurable_const.aemeasurable
    rw [hprod,
      MeasureTheory.lintegral_const_mul _ (ENNReal.measurable_ofReal.pow_const k),
      lintegral_ofReal_pow_expMeasure_one k, MeasureTheory.lintegral_one,
      MeasureTheory.measure_univ, mul_one, ← ENNReal.ofReal_pow hb k,
      ← ENNReal.ofReal_mul (pow_nonneg hb k), psiFunc_singleton, mul_comm]
  have hg_int : (∫⁻ p, g p ^ (k : ℝ) ∂expProdMeasure (b :: l)) =
      ENNReal.ofReal (psiFunc k M) := by
    have hg_eq : ∀ p : ℝ × expProdSpace l,
        g p ^ (k : ℝ) = 1 * (expLinearForm l p.2) ^ k := by
      intro p
      rw [ENNReal.rpow_natCast, one_mul]
    change (∫⁻ p : ℝ × expProdSpace l, g p ^ (k : ℝ) ∂
      (ProbabilityTheory.expMeasure 1).prod (expProdMeasure l)) = _
    simp_rw [hg_eq]
    let _ : MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
      ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
    have hprod := MeasureTheory.lintegral_prod_mul (μ := ProbabilityTheory.expMeasure 1)
      (ν := expProdMeasure l)
      (f := fun _ : ℝ ↦ (1 : ℝ≥0∞))
      (g := fun y : expProdSpace l ↦ (expLinearForm l y) ^ k)
      measurable_const.aemeasurable
      ((measurable_expLinearForm l).pow_const k).aemeasurable
    rw [hprod,
      MeasureTheory.lintegral_one, MeasureTheory.measure_univ, one_mul,
      lintegral_pow_expLinearForm l hl_nn k, hl_coe]
  rw [hfg_int, hf_int, hg_int] at hmink
  have hbM_nn : 0 ≤ psiFunc k (b ::ₘ M) := by
    refine psiFunc_nonneg k fun x hx ↦ ?_
    rcases Multiset.mem_cons.mp hx with rfl | hxM
    · exact hb
    · exact hM x hxM
  have hb_psi_nn : 0 ≤ psiFunc k {b} :=
    psiFunc_nonneg k (by simp [hb])
  have hM_psi_nn : 0 ≤ psiFunc k M := psiFunc_nonneg k hM
  rw [ENNReal.ofReal_rpow_of_nonneg hbM_nn hinv_nn,
    ENNReal.ofReal_rpow_of_nonneg hb_psi_nn hinv_nn,
    ENNReal.ofReal_rpow_of_nonneg hM_psi_nn hinv_nn,
    ← ENNReal.ofReal_add (Real.rpow_nonneg hb_psi_nn _) (Real.rpow_nonneg hM_psi_nn _)] at hmink
  have hrpow_le :
      psiFunc k (b ::ₘ M) ^ ((1 : ℝ) / (k : ℝ)) ≤
        psiFunc k {b} ^ ((1 : ℝ) / (k : ℝ)) + psiFunc k M ^ ((1 : ℝ) / (k : ℝ)) :=
    (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (Real.rpow_nonneg hb_psi_nn _) (Real.rpow_nonneg hM_psi_nn _))).mp hmink
  have hpow_le := pow_le_pow_left₀ (Real.rpow_nonneg hbM_nn _) hrpow_le k
  have hlhs : (psiFunc k (b ::ₘ M) ^ ((1 : ℝ) / (k : ℝ))) ^ k = psiFunc k (b ::ₘ M) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbM_nn, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
  rwa [hlhs] at hpow_le

/-- Combined four-part properties of `psiFunc k`: load-power bounds, degree-step bound,
$L^k$-norm subadditivity under element insertion, and the exact insertion recurrence. -/
theorem psiFunc_properties {k : ℕ} (hk : 1 ≤ k) {M : Multiset ℝ} (hM : ∀ x ∈ M, 0 ≤ x)
    {b : ℝ} (hb : 0 ≤ b) :
    (M.sum ^ k ≤ psiFunc k M ∧ psiFunc k M ≤ (Nat.factorial k : ℝ) * M.sum ^ k) ∧
      psiFunc k M ≤ (k : ℝ) * psiFunc 1 M * psiFunc (k - 1) M ∧
      psiFunc k (b ::ₘ M) ≤
        (psiFunc k {b} ^ ((1 : ℝ) / (k : ℝ)) + psiFunc k M ^ ((1 : ℝ) / (k : ℝ))) ^ k ∧
      psiFunc k (b ::ₘ M) - psiFunc k M = (k : ℝ) * b * psiFunc (k - 1) (b ::ₘ M) :=
  ⟨psiFunc_sum_pow_bounds k hM,
    psiFunc_le_mul_psiFunc_one_pred hk hM,
    psiFunc_cons_le_rpow_add hk hM hb,
    psiFunc_cons_sub hk M b⟩

/-! ### Multiplicative Worst-Case Weight-Insertion Bound -/

private theorem hsymm_mono_degree_of_exists_ge_one {M : Multiset ℝ}
    (hM : ∀ x ∈ M, 0 ≤ x) (h1 : ∃ x ∈ M, 1 ≤ x) {j k : ℕ} (hjk : j ≤ k) :
    Multiset.hsymm M j ≤ Multiset.hsymm M k := by
  obtain ⟨x, hxM, hx1⟩ := h1
  obtain ⟨N, rfl⟩ := Multiset.exists_cons_of_mem hxM
  have hN : ∀ y ∈ N, 0 ≤ y := fun y hy ↦ hM y (Multiset.mem_cons_of_mem hy)
  refine Nat.le_induction le_rfl (fun m _ ihm ↦ ihm.trans ?_) k hjk
  rw [Multiset.hsymm_cons]
  have hN_nn : 0 ≤ Multiset.hsymm N (m + 1) := hsymm_nonneg (m + 1) hN
  have hM_nn : 0 ≤ Multiset.hsymm (x ::ₘ N) m := hsymm_nonneg m hM
  have hmul : Multiset.hsymm (x ::ₘ N) m ≤ x * Multiset.hsymm (x ::ₘ N) m := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hx1 hM_nn
  linarith

/-- Inserting a weight `W ≥ 1` into a nonnegative multiset `M` containing at least one weight
`≥ 1` increases `psiFunc k` by at most the multiplicative factor `1 + k! * W ^ k`. -/
theorem psiFunc_cons_le_one_add_factorial_mul_pow (k : ℕ) {M : Multiset ℝ}
    (hM : ∀ x ∈ M, 0 ≤ x) (h1 : ∃ x ∈ M, 1 ≤ x) {W : ℝ} (hW : 1 ≤ W) :
    psiFunc k (W ::ₘ M) ≤ (1 + (Nat.factorial k : ℝ) * W ^ k) * psiFunc k M := by
  rw [psiFunc_def, psiFunc_def, ← mul_assoc, mul_comm (1 + (Nat.factorial k : ℝ) * W ^ k),
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [hsymm_cons_eq_sum_range, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero]
  have hMk_nn : 0 ≤ Multiset.hsymm M k := hsymm_nonneg k hM
  have hWk_nn : 0 ≤ W ^ k := pow_nonneg (zero_le_one.trans hW) k
  have hsum_le :
      ∑ i ∈ Finset.range k, W ^ (i + 1) * Multiset.hsymm M (k - (i + 1)) ≤
        (k : ℝ) * (W ^ k * Multiset.hsymm M k) := by
    calc
      ∑ i ∈ Finset.range k, W ^ (i + 1) * Multiset.hsymm M (k - (i + 1))
          ≤ ∑ _i ∈ Finset.range k, W ^ k * Multiset.hsymm M k := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hik : i + 1 ≤ k := Finset.mem_range.mp hi
            have hpow : W ^ (i + 1) ≤ W ^ k := pow_le_pow_right₀ hW hik
            have hdeg : Multiset.hsymm M (k - (i + 1)) ≤ Multiset.hsymm M k :=
              hsymm_mono_degree_of_exists_ge_one hM h1 (Nat.sub_le k (i + 1))
            exact mul_le_mul hpow hdeg
              (hsymm_nonneg (k - (i + 1)) hM) hWk_nn
      _ = (k : ℝ) * (W ^ k * Multiset.hsymm M k) := by
          simp
  have hk_fac : (k : ℝ) ≤ (Nat.factorial k : ℝ) := by
    exact_mod_cast Nat.self_le_factorial k
  have hfac_mul :
      (k : ℝ) * (W ^ k * Multiset.hsymm M k) ≤
        (Nat.factorial k : ℝ) * (W ^ k * Multiset.hsymm M k) :=
    mul_le_mul_of_nonneg_right hk_fac (mul_nonneg hWk_nn hMk_nn)
  linarith

end Papers.arxiv_2208_11309
