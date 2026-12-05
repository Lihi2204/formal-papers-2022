module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Subharmonic solutions for a class of predator-prey models
   with degenerate weights in periodic environments", arXiv:2212.11280 (v1),
   https://arxiv.org/abs/2212.11280. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2212_11280.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Diagonal Iterated Exponential Maps and Chebyshev Bifurcation Polynomials

Diagonal orbit equations, `phiSubharm`/`psiSubharm` subharmonic bifurcation functions, and the
Chebyshev bifurcation polynomials `pBifPoly n` and `qBifPoly n`
(`\label{sec2.1}`–`\label{sec2.2}`, equations `(ii.19)`–`(ii.20)` of `arXiv:2212.11280v1`,
`LG-MH-Z4.tex`). -/

@[expose] public section
namespace Papers.arxiv_2212_11280
open Function Polynomial Real Set
open Finset (range sum_attach sum_congr sum_range_succ sum_sub_distrib sum_const card_range)

/-! ### 1. Iterated Exponential Orbit Factors, Reversibility, and Subharmonic Scalar Functions -/
/-- Iterated exponential factors `E_n(r, x)` governing diagonal orbits of single-hump shear maps. -/
noncomputable def expIterE : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | n + 1, r, x =>
    if h : Even (n + 1) then
      exp ((x * (range ((n + 1) / 2)).attach.sum (fun i ↦
        have : 2 * i.1 + 1 < n + 1 := by
          obtain ⟨m, hm⟩ := h; have := Finset.mem_range.mp i.2; omega
        expIterE (2 * i.1 + 1) r x) - (((n + 1) / 2 : ℕ) : ℝ)) * r)
    else
      exp ((((n / 2 : ℕ) + 1 : ℝ) - x * (range (n / 2 + 1)).attach.sum (fun i ↦
        have : 2 * i.1 < n + 1 := by have := Finset.mem_range.mp i.2; omega
        expIterE (2 * i.1) r x)) * r)
@[simp] theorem expIterE_zero (r x : ℝ) : expIterE 0 r x = 1 := by simp [expIterE]
/-- Closed sum formula for even-indexed `expIterE (2 * k) r x`. -/
theorem expIterE_two_mul (k : ℕ) (r x : ℝ) :
    expIterE (2 * k) r x = exp ((x * ∑ i ∈ range k, expIterE (2 * i + 1) r x - (k : ℝ)) * r) := by
  rcases k with _ | m; · simp
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 from rfl, expIterE, dite_eq_left ⟨m + 1, by ring⟩]
  dsimp only; rw [sum_attach _ (fun j ↦ expIterE (2 * j + 1) r x),
    show (2 * m + 1 + 1) / 2 = m + 1 by omega]
/-- Closed sum formula for odd-indexed `expIterE (2 * k + 1) r x`. -/
theorem expIterE_two_mul_add_one (k : ℕ) (r x : ℝ) : expIterE (2 * k + 1) r x =
    exp (((k + 1 : ℝ) - x * ∑ i ∈ range (k + 1), expIterE (2 * i) r x) * r) := by
  rw [expIterE, dite_eq_right (fun ⟨m, hm⟩ ↦ by omega)]; dsimp only
  rw [sum_attach _ (fun j ↦ expIterE (2 * j) r x), show (2 * k) / 2 = k by omega]
/-- Every `expIterE n r x` is strictly positive. -/
theorem expIterE_pos (n : ℕ) (r x : ℝ) : 0 < expIterE n r x := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [expIterE_two_mul]; exact exp_pos _
  · rw [expIterE_two_mul_add_one]; exact exp_pos _
/-- At the equilibrium value `x = 1`, `expIterE n r 1 = 1` for all `n` and `r`. -/
@[simp] theorem expIterE_one (n : ℕ) (r : ℝ) : expIterE n r 1 = 1 := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [expIterE_two_mul]; rcases k with _ | m; · simp
      rw [one_mul, sum_congr rfl fun i hi ↦ ih _ (by have := Finset.mem_range.mp hi; omega)]; simp
    · rw [expIterE_two_mul_add_one, one_mul,
        sum_congr rfl fun i hi ↦ ih _ (by have := Finset.mem_range.mp hi; omega)]; simp
private lemma expIterE_two_mul_succ (k : ℕ) (r x : ℝ) : expIterE (2 * (k + 1)) r x =
    expIterE (2 * k) r x * exp ((x * expIterE (2 * k + 1) r x - 1) * r) := by
  rw [expIterE_two_mul (k + 1), sum_range_succ, expIterE_two_mul k, ← exp_add]; push_cast; ring_nf
private lemma expIterE_two_mul_add_three (k : ℕ) (r x : ℝ) : expIterE (2 * (k + 1) + 1) r x =
    expIterE (2 * k + 1) r x * exp ((1 - x * expIterE (2 * (k + 1)) r x) * r) := by
  rw [expIterE_two_mul_add_one (k + 1), sum_range_succ, expIterE_two_mul_add_one k, ← exp_add]
  push_cast; ring_nf
/-- Scalar subharmonic bifurcation function `φ_n(r, x) = ∑_{j < n} (x E_j(r, x) - 1)` for `AB`. -/
noncomputable def phiSubharm (n : ℕ) (r x : ℝ) : ℝ := ∑ j ∈ range n, (x * expIterE j r x - 1)
theorem phiSubharm_def (n : ℕ) (r x : ℝ) :
    phiSubharm n r x = ∑ j ∈ range n, (x * expIterE j r x - 1) := rfl
@[simp] theorem phiSubharm_zero (r x : ℝ) : phiSubharm 0 r x = 0 := by simp [phiSubharm]
theorem phiSubharm_succ (n : ℕ) (r x : ℝ) :
    phiSubharm (n + 1) r x = phiSubharm n r x - 1 + x * expIterE n r x := by
  rw [phiSubharm, sum_range_succ, phiSubharm]; ring
@[simp] theorem phiSubharm_one_right (n : ℕ) (r : ℝ) : phiSubharm n r 1 = 0 := by simp [phiSubharm]
/-- Scalar subharmonic bifurcation function `ψ_n(r, x) = ∑_{j < n} (x E_j(-r, x) - 1)` for `BA`. -/
noncomputable def psiSubharm (n : ℕ) (r x : ℝ) : ℝ := ∑ j ∈ range n, (x * expIterE j (-r) x - 1)
theorem psiSubharm_def (n : ℕ) (r x : ℝ) :
    psiSubharm n r x = ∑ j ∈ range n, (x * expIterE j (-r) x - 1) := rfl
theorem psiSubharm_eq_phiSubharm_neg (n : ℕ) (r x : ℝ) :
    psiSubharm n r x = phiSubharm n (-r) x := rfl
@[simp] theorem psiSubharm_one_right (n : ℕ) (r : ℝ) : psiSubharm n r 1 = 0 := by simp [psiSubharm]
/-- Rescaling identity absorbing `lam` into the hump integrals `(lam * A, lam * B)`. -/
theorem singleHumpMapAB_eq_one_mul (lam A B : ℝ) :
    singleHumpMapAB lam A B = singleHumpMapAB 1 (lam * A) (lam * B) := by
  funext p; ext <;> simp only [singleHumpMapAB_apply, alphaShear_apply, betaShear_apply] <;> ring_nf
/-- Rescaling identity for `singleHumpMapBA` absorbing `lam` into `(lam * A, lam * B)`. -/
theorem singleHumpMapBA_eq_one_mul (lam A B : ℝ) :
    singleHumpMapBA lam A B = singleHumpMapBA 1 (lam * A) (lam * B) := by
  funext p; ext <;> simp only [singleHumpMapBA_apply, alphaShear_apply, betaShear_apply] <;> ring_nf
/-- Coordinate reflection `Prod.swap` conjugates `singleHumpMapAB (-lam) B A` to `BA`. -/
theorem swap_singleHumpMapAB_swap (lam A B : ℝ) (p : ℝ × ℝ) :
    Prod.swap (singleHumpMapAB (-lam) B A (Prod.swap p)) = singleHumpMapBA lam A B p := by
  ext <;> simp only [Prod.swap, singleHumpMapAB_apply, singleHumpMapBA_apply, alphaShear_apply,
    betaShear_apply] <;> ring_nf
/-- Iterated coordinate reflection conjugating `singleHumpMapAB (-lam) A A` to `BA`. -/
theorem swap_iterate_singleHumpMapAB_swap (lam A : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    Prod.swap ((singleHumpMapAB (-lam) A A)^[n] (Prod.swap p)) = (singleHumpMapBA lam A A)^[n] p :=
  Nat.recOn n (by simp) (fun m ih ↦ by
    rw [iterate_succ_apply', iterate_succ_apply', ← ih]
    simpa [Prod.swap_swap] using
      swap_singleHumpMapAB_swap lam A A ((singleHumpMapAB (-lam) A A)^[m] p.swap).swap)
/-- Exact `k`-step diagonal orbit formula for `singleHumpMapAB lam A A` (`k ≥ 1`). -/
theorem singleHumpMapAB_iterate_diag {k : ℕ} (hk : 1 ≤ k) (lam A x : ℝ) :
    (singleHumpMapAB lam A A)^[k] (x, x) =
      (x * expIterE (2 * k - 1) (lam * A) x, x * expIterE (2 * k) (lam * A) x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); clear hk; set r := lam * A
  induction m with
  | zero =>
    have h1 : expIterE 1 r x = exp ((1 - x) * r) := by simpa using expIterE_two_mul_add_one 0 r x
    have h2 : expIterE (2 * 1) r x = exp ((x * expIterE 1 r x - 1) * r) := by
      simpa using expIterE_two_mul 1 r x
    change singleHumpMapAB lam A A (x, x) = (x * expIterE 1 r x, x * expIterE (2 * 1) r x)
    ext <;> simp only [singleHumpMapAB_apply, alphaShear_apply, betaShear_apply, h1, h2, r] <;>
      ring_nf
  | succ m ih =>
    rw [iterate_succ_apply', ih, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      show 2 * (m + 2) - 1 = 2 * (m + 1) + 1 by omega, show 2 * (m + 2) = 2 * (m + 1 + 1) by omega]
    simp only [singleHumpMapAB_apply, alphaShear_apply, betaShear_apply]
    have hu : x * expIterE (2 * m + 1) r x * exp ((1 - x * expIterE (2 * (m + 1)) r x) * lam * A) =
        x * expIterE (2 * (m + 1) + 1) r x := by
      rw [expIterE_two_mul_add_three m r x, mul_assoc, mul_assoc]
    rw [hu]; exact Prod.ext rfl (by rw [expIterE_two_mul_succ (m + 1) r x, mul_assoc, mul_assoc])
/-- Exact `k`-step diagonal orbit formula for `singleHumpMapBA lam A A` (`k ≥ 1`). -/
theorem singleHumpMapBA_iterate_diag {k : ℕ} (hk : 1 ≤ k) (lam A x : ℝ) :
    (singleHumpMapBA lam A A)^[k] (x, x) =
      (x * expIterE (2 * k) (-(lam * A)) x, x * expIterE (2 * k - 1) (-(lam * A)) x) := by
  rw [← swap_iterate_singleHumpMapAB_swap lam A k (x, x)]
  change Prod.swap ((singleHumpMapAB (-lam) A A)^[k] (x, x)) = _
  rw [singleHumpMapAB_iterate_diag hk (-lam) A x, neg_mul]; rfl
private lemma iterate_inv_pair {F G : ℝ × ℝ → ℝ × ℝ} (hFG : LeftInverse G F) (n : ℕ) (p : ℝ × ℝ) :
    G^[n] (F^[n] p) = p := by
  induction n generalizing p with | zero => rfl | succ m ih =>
    rw [iterate_succ_apply', iterate_succ_apply, ih (F p), hFG p]
private lemma sum_even_add_odd_range (f : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ range m, f (2 * i)) + (∑ i ∈ range m, f (2 * i + 1)) = ∑ j ∈ range (2 * m), f j := by
  induction m with | zero => simp | succ k ih =>
    rw [sum_range_succ, sum_range_succ (f := fun i ↦ f (2 * i + 1)),
      show 2 * (k + 1) = 2 * k + 1 + 1 by omega, sum_range_succ, sum_range_succ, ← ih]; ring
/-- Diagonal points `(x, x)` (`x > 0`) fixed by `(singleHumpMapAB lam A A)^[n]` (`n ≥ 1`,
`lam * A ≠ 0`) are precisely the positive zeros of `phiSubharm n (lam * A)`. -/
theorem singleHumpMapAB_iterate_diag_eq_iff {n : ℕ} (hn : 1 ≤ n) {lam A x : ℝ}
    (hr : lam * A ≠ 0) (hx : 0 < x) :
    (singleHumpMapAB lam A A)^[n] (x, x) = (x, x) ↔ phiSubharm n (lam * A) x = 0 := by
  set P := singleHumpMapAB lam A A; set Q := singleHumpMapBA (-lam) A A; set r := lam * A
  have hQP : LeftInverse Q P := singleHumpMapBA_neg_comp_AB lam A A
  have hPQ : LeftInverse P Q := fun q ↦ by simpa using singleHumpMapAB_neg_comp_BA (-lam) A A q
  have hrev (k : ℕ) (p : ℝ × ℝ) : Q^[k] p = Prod.swap (P^[k] (Prod.swap p)) := by
    simpa using (swap_iterate_singleHumpMapAB_swap (-lam) A k p).symm
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    have hhalf : P^[2 * m] (x, x) = (x, x) ↔ (P^[m] (x, x)).1 = (P^[m] (x, x)).2 := by
      rw [show 2 * m = m + m by omega, iterate_add_apply]
      refine ⟨fun h ↦ ?_, fun h ↦ by
        rw [show P^[m] (x, x) = Q^[m] (x, x) from hrev m _ ▸ Prod.ext h h.symm,
          iterate_inv_pair hPQ]⟩
      have h1 := congrArg (Q^[m]) h; rw [iterate_inv_pair hQP, hrev] at h1
      exact congrArg Prod.fst h1
    rw [hhalf, singleHumpMapAB_iterate_diag hm, mul_right_inj' hx.ne',
      show 2 * m - 1 = 2 * (m - 1) + 1 by omega, expIterE_two_mul_add_one, expIterE_two_mul,
      exp_eq_exp, mul_eq_mul_right_iff, or_iff_left hr, show m - 1 + 1 = m by omega,
      show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by exact_mod_cast (show m - 1 + 1 = m by omega),
      phiSubharm, ← sum_even_add_odd_range (fun j ↦ x * expIterE j r x - 1) m, sum_sub_distrib,
      sum_sub_distrib, sum_const, card_range, nsmul_one, ← Finset.mul_sum, ← Finset.mul_sum]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · have hhalf : P^[2 * m + 1] (x, x) = (x, x) ↔
        (alphaShear lam A (P^[m] (x, x))).1 = (alphaShear lam A (P^[m] (x, x))).2 := by
      rw [show 2 * m + 1 = m + (1 + m) by omega, iterate_add_apply, iterate_add_apply, iterate_one]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h1 := congrArg (betaShear (-lam) A ∘ Q^[m]) h
        simp only [comp_apply, P, singleHumpMapAB_apply] at h1
        rw [iterate_inv_pair hQP, betaShear_inv, hrev] at h1
        have h2 : betaShear (-lam) A (Prod.swap (P^[m] (x, x))) =
            Prod.swap (alphaShear lam A (P^[m] (x, x))) := by
          ext <;> simp only [betaShear_apply, alphaShear_apply, Prod.swap]; ring_nf
        exact congrArg Prod.fst (h2 ▸ h1)
      · have h1 : P (P^[m] (x, x)) = Q^[m] (x, x) := by
          rw [hrev]; change P (P^[m] (x, x)) = Prod.swap (P^[m] (x, x))
          simp only [P, singleHumpMapAB_apply]; rw [← (Prod.ext h.symm h :
            Prod.swap (alphaShear lam A (P^[m] (x, x))) = alphaShear lam A (P^[m] (x, x)))]
          ext <;> simp only [betaShear_apply, alphaShear_apply, Prod.swap, mul_assoc, ← exp_add]
          · rfl
          · rw [show (1 - (P^[m] (x, x)).2) * (lam * A) + ((P^[m] (x, x)).2 - 1) * (lam * A) = 0 by
              ring, exp_zero, mul_one]
        rw [h1, iterate_inv_pair hPQ]
    have hal : alphaShear lam A (P^[m] (x, x)) =
        (x * expIterE (2 * m + 1) r x, x * expIterE (2 * m) r x) := by
      rcases m with _ | k
      · have h1 : expIterE 1 r x = exp ((1 - x) * r) := by
          simpa using expIterE_two_mul_add_one 0 r x
        ext <;> simp only [alphaShear_apply, iterate_zero_apply, h1, Nat.mul_zero, expIterE_zero,
          mul_one, r]; ring_nf
      · rw [singleHumpMapAB_iterate_diag (Nat.succ_pos k),
          show 2 * (k + 1) - 1 = 2 * k + 1 by omega, expIterE_two_mul_add_three k r x,
          alphaShear_apply, mul_assoc, mul_assoc]
    rw [hhalf, hal, mul_right_inj' hx.ne', expIterE_two_mul_add_one, expIterE_two_mul, exp_eq_exp,
      mul_eq_mul_right_iff, or_iff_left hr, phiSubharm, sum_range_succ (n := 2 * m),
      sum_range_succ (n := m), ← sum_even_add_odd_range (fun j ↦ x * expIterE j r x - 1) m,
      sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_one, ← Finset.mul_sum,
      ← Finset.mul_sum]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Diagonal points `(x, x)` (`x > 0`) fixed by `(singleHumpMapBA lam A A)^[n]` (`n ≥ 1`,
`lam * A ≠ 0`) are precisely the positive zeros of `psiSubharm n (lam * A)`. -/
theorem singleHumpMapBA_iterate_diag_eq_iff {n : ℕ} (hn : 1 ≤ n) {lam A x : ℝ}
    (hr : lam * A ≠ 0) (hx : 0 < x) :
    (singleHumpMapBA lam A A)^[n] (x, x) = (x, x) ↔ psiSubharm n (lam * A) x = 0 := by
  have hinv : (singleHumpMapBA lam A A)^[n] (x, x) = (x, x) ↔
      (singleHumpMapAB (-lam) A A)^[n] (x, x) = (x, x) :=
    ⟨fun h ↦ by simpa [iterate_inv_pair (singleHumpMapAB_neg_comp_BA lam A A), eq_comm] using
        congrArg (singleHumpMapAB (-lam) A A)^[n] h,
     fun h ↦ by simpa [iterate_inv_pair (fun q ↦ by
        simpa using singleHumpMapBA_neg_comp_AB (-lam) A A q), eq_comm] using
        congrArg (singleHumpMapBA lam A A)^[n] h⟩
  rw [hinv, singleHumpMapAB_iterate_diag_eq_iff hn (by simpa using hr) hx, neg_mul,
    psiSubharm_eq_phiSubharm_neg]

/-! ### 2. Bifurcation Polynomials, Derivatives at Equilibrium, and Exact Real Roots -/
/-- Auxiliary paired recurrence `(pEvenDiv k, pOdd k)` for the bifurcation polynomials. -/
noncomputable def pBifPair : ℕ → ℝ[X] × ℝ[X]
  | 0 => (0, 1)
  | k + 1 => let p := pBifPair k; let d := p.2 - p.1; (d, (4 - X ^ 2) * d - p.2)
/-- Reduced even-index bifurcation polynomial `p_{2k}(X) / (2 - X)`. -/
noncomputable def pEvenDiv (k : ℕ) : ℝ[X] := (pBifPair k).1
/-- Odd-index bifurcation polynomial `p_{2k+1}(X)`. -/
noncomputable def pOdd (k : ℕ) : ℝ[X] := (pBifPair k).2
@[simp] theorem pEvenDiv_zero : pEvenDiv 0 = 0 := rfl
@[simp] theorem pOdd_zero : pOdd 0 = 1 := rfl
theorem pEvenDiv_succ (k : ℕ) : pEvenDiv (k + 1) = pOdd k - pEvenDiv k := rfl
theorem pOdd_succ (k : ℕ) : pOdd (k + 1) = (4 - X ^ 2) * pEvenDiv (k + 1) - pOdd k := rfl
/-- Single-hump `α`-then-`β` bifurcation polynomial `p_n(X)` in `r = A λ`. -/
noncomputable def pBifPoly (n : ℕ) : ℝ[X] :=
  if Even n then (2 - X) * pEvenDiv (n / 2) else pOdd (n / 2)
theorem pBifPoly_def (n : ℕ) :
    pBifPoly n = if Even n then (2 - X) * pEvenDiv (n / 2) else pOdd (n / 2) := rfl
@[simp] theorem pBifPoly_two_mul (k : ℕ) : pBifPoly (2 * k) = (2 - X) * pEvenDiv k := by
  simp [pBifPoly]
@[simp] theorem pBifPoly_two_mul_add_one (k : ℕ) : pBifPoly (2 * k + 1) = pOdd k := by
  simp [pBifPoly, show ¬ Even (2 * k + 1) from fun ⟨m, hm⟩ ↦ by omega,
    show (2 * k + 1) / 2 = k by omega]
@[simp] theorem pBifPoly_zero : pBifPoly 0 = 0 := by simpa using pBifPoly_two_mul 0
@[simp] theorem pBifPoly_one : pBifPoly 1 = 1 := by simpa using pBifPoly_two_mul_add_one 0
/-- Single-hump `β`-then-`α` bifurcation polynomial `q_n(X) = p_n(-X)` in `r = A λ`. -/
noncomputable def qBifPoly (n : ℕ) : ℝ[X] := (pBifPoly n).comp (-X)
theorem qBifPoly_def (n : ℕ) : qBifPoly n = (pBifPoly n).comp (-X) := rfl
@[simp] theorem eval_qBifPoly (n : ℕ) (r : ℝ) : (qBifPoly n).eval r = (pBifPoly n).eval (-r) := by
  simp [qBifPoly]
private lemma hasDerivAt_even_odd_sum_one (k : ℕ) (r : ℝ) :
    ∃ A B : ℝ, HasDerivAt (fun x ↦ ∑ i ∈ range k, (x * expIterE (2 * i) r x - 1)) A 1 ∧
      HasDerivAt (fun x ↦ ∑ i ∈ range k, (x * expIterE (2 * i + 1) r x - 1)) B 1 ∧
      HasDerivAt (fun x ↦ ∑ i ∈ range (k + 1), (x * expIterE (2 * i) r x - 1))
        ((pOdd k).eval r - B) 1 ∧
      A + B = (2 - r) * (pEvenDiv k).eval r ∧
      1 + r * B = (pOdd k).eval r - (2 - r) * (pEvenDiv k).eval r := by
  induction k with
  | zero =>
    have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 1 := hasDerivAt_const 1 0
    have h1 : HasDerivAt (fun x : ℝ ↦ x * expIterE 0 r x - 1) 1 1 := by
      simpa using (hasDerivAt_id' (1 : ℝ)).sub_const 1
    exact ⟨0, 0, by simpa using h0, by simpa using h0, by simpa using h1, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨_, B, _, hB, hA', ih1, ih2⟩ := ih
    have hE2k1 : HasDerivAt (fun x ↦ expIterE (2 * k + 1) r x) (-r * ((pOdd k).eval r - B)) 1 := by
      have hfn : (fun x ↦ expIterE (2 * k + 1) r x) =
          fun x ↦ exp (-(∑ i ∈ range (k + 1), (x * expIterE (2 * i) r x - 1)) * r) := by
        funext x; rw [expIterE_two_mul_add_one, sum_sub_distrib, sum_const, card_range, nsmul_one,
          ← Finset.mul_sum]; push_cast; ring_nf
      have hexp := (hA'.fun_neg.mul_const r).exp
      have hz : -(∑ i ∈ range (k + 1), ((1 : ℝ) * expIterE (2 * i) r 1 - 1)) * r = 0 := by simp
      rw [hfn]; rw [hz, exp_zero, one_mul] at hexp; exact hexp.congr_deriv (by ring)
    set B' := B + 1 - r * ((pOdd k).eval r - B)
    have hB' : HasDerivAt (fun x ↦ ∑ i ∈ range (k + 1), (x * expIterE (2 * i + 1) r x - 1))
        B' 1 := by
      rw [show (fun x ↦ ∑ i ∈ range (k + 1), (x * expIterE (2 * i + 1) r x - 1)) =
        fun x ↦ (∑ i ∈ range k, (x * expIterE (2 * i + 1) r x - 1)) +
          (x * expIterE (2 * k + 1) r x - 1) from funext fun _ ↦ sum_range_succ _ k]
      exact (hB.add (((hasDerivAt_id' (1 : ℝ)).fun_mul hE2k1).sub_const 1)).congr_deriv
        (by simp only [expIterE_one, B']; ring)
    have ih1' : (pOdd k).eval r - B + B' = (2 - r) * (pEvenDiv (k + 1)).eval r := by
      simp only [pEvenDiv_succ, eval_sub, B']; linear_combination ih2
    have ih2' : 1 + r * B' = (pOdd (k + 1)).eval r - (2 - r) * (pEvenDiv (k + 1)).eval r := by
      simp only [pOdd_succ, pEvenDiv_succ, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, B']
      linear_combination (1 + r) * ih2
    have hE2k2 : HasDerivAt (fun x ↦ expIterE (2 * (k + 1)) r x) (r * B') 1 := by
      have hfn : (fun x ↦ expIterE (2 * (k + 1)) r x) =
          fun x ↦ exp ((∑ i ∈ range (k + 1), (x * expIterE (2 * i + 1) r x - 1)) * r) := by
        funext x; rw [expIterE_two_mul, sum_sub_distrib, sum_const, card_range, nsmul_one,
          ← Finset.mul_sum]
      have hexp := (hB'.mul_const r).exp
      have hz : (∑ i ∈ range (k + 1), ((1 : ℝ) * expIterE (2 * i + 1) r 1 - 1)) * r = 0 := by simp
      rw [hfn]; rw [hz, exp_zero, one_mul] at hexp; exact hexp.congr_deriv (mul_comm B' r)
    have hA'' : HasDerivAt (fun x ↦ ∑ i ∈ range (k + 2), (x * expIterE (2 * i) r x - 1))
        ((pOdd (k + 1)).eval r - B') 1 := by
      rw [show (fun x ↦ ∑ i ∈ range (k + 2), (x * expIterE (2 * i) r x - 1)) =
        fun x ↦ (∑ i ∈ range (k + 1), (x * expIterE (2 * i) r x - 1)) +
          (x * expIterE (2 * (k + 1)) r x - 1) from funext fun _ ↦ sum_range_succ _ (k + 1)]
      exact (hA'.add (((hasDerivAt_id' (1 : ℝ)).fun_mul hE2k2).sub_const 1)).congr_deriv
        (by simp only [expIterE_one, mul_one, one_mul]; linarith)
    exact ⟨_, B', hA', hB', hA'', ih1', ih2'⟩
/-- The partial derivative of `phiSubharm n r` at `x = 1` equals `(pBifPoly n).eval r`. -/
theorem hasDerivAt_phiSubharm_one (n : ℕ) (r : ℝ) :
    HasDerivAt (fun x ↦ phiSubharm n r x) ((pBifPoly n).eval r) 1 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨A, B, hA, hB, _, h1, _⟩ := hasDerivAt_even_odd_sum_one k r
    have hfn : (fun x ↦ phiSubharm (2 * k) r x) = fun x ↦
        (∑ i ∈ range k, (x * expIterE (2 * i) r x - 1)) +
          ∑ i ∈ range k, (x * expIterE (2 * i + 1) r x - 1) :=
      funext fun x ↦ (sum_even_add_odd_range (fun j ↦ x * expIterE j r x - 1) k).symm
    rw [hfn]; exact (hA.add hB).congr_deriv (by simp [h1])
  · obtain ⟨_, B, _, hB, hA', _, _⟩ := hasDerivAt_even_odd_sum_one k r
    have hfn : (fun x ↦ phiSubharm (2 * k + 1) r x) = fun x ↦
        (∑ i ∈ range (k + 1), (x * expIterE (2 * i) r x - 1)) +
          ∑ i ∈ range k, (x * expIterE (2 * i + 1) r x - 1) := funext fun x ↦ by
      rw [phiSubharm, sum_range_succ, ← sum_even_add_odd_range (fun j ↦ x * expIterE j r x - 1) k,
        sum_range_succ]; ring
    rw [hfn]; exact (hA'.add hB).congr_deriv (by simp)
@[simp] theorem deriv_phiSubharm_one (n : ℕ) (r : ℝ) :
    deriv (fun x ↦ phiSubharm n r x) 1 = (pBifPoly n).eval r :=
  (hasDerivAt_phiSubharm_one n r).deriv
/-- The partial derivative of `psiSubharm n r` at `x = 1` equals `(qBifPoly n).eval r`. -/
theorem hasDerivAt_psiSubharm_one (n : ℕ) (r : ℝ) :
    HasDerivAt (fun x ↦ psiSubharm n r x) ((qBifPoly n).eval r) 1 := by
  simpa [psiSubharm_eq_phiSubharm_neg, eval_qBifPoly] using hasDerivAt_phiSubharm_one n (-r)
@[simp] theorem deriv_psiSubharm_one (n : ℕ) (r : ℝ) :
    deriv (fun x ↦ psiSubharm n r x) 1 = (qBifPoly n).eval r :=
  (hasDerivAt_psiSubharm_one n r).deriv
private lemma pEvenDiv_and_pOdd_comp_neg (k : ℕ) :
    (pEvenDiv k).comp (-X) = pEvenDiv k ∧ (pOdd k).comp (-X) = pOdd k := by
  induction k with | zero => simp | succ k ih =>
    have hd : (pEvenDiv (k + 1)).comp (-X) = pEvenDiv (k + 1) := by
      rw [pEvenDiv_succ, sub_comp, ih.1, ih.2, ← pEvenDiv_succ]
    exact ⟨hd, by rw [pOdd_succ, sub_comp, mul_comp, sub_comp, pow_comp, X_comp,
      show (4 : ℝ[X]).comp (-X) = 4 from C_comp, neg_sq, hd, ih.2, ← pOdd_succ]⟩
@[simp] theorem qBifPoly_two_mul (k : ℕ) : qBifPoly (2 * k) = (2 + X) * pEvenDiv k := by
  rw [qBifPoly, pBifPoly_two_mul, mul_comp, sub_comp, X_comp,
    show (2 : ℝ[X]).comp (-X) = 2 from C_comp, (pEvenDiv_and_pOdd_comp_neg k).1, sub_neg_eq_add]
@[simp] theorem qBifPoly_two_mul_add_one (k : ℕ) : qBifPoly (2 * k + 1) = pBifPoly (2 * k + 1) := by
  rw [qBifPoly, pBifPoly_two_mul_add_one, (pEvenDiv_and_pOdd_comp_neg k).2]
/-- Odd-order bifurcation polynomials coincide: `q_{2n-1} = p_{2n-1}` for `n ≥ 1`. -/
theorem qBifPoly_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    qBifPoly (2 * n - 1) = pBifPoly (2 * n - 1) := by
  rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, qBifPoly_two_mul_add_one]
/-- Polynomial identity `(2 - X) q_{2n}(X) = (2 + X) p_{2n}(X)` for even orders. -/
theorem two_sub_X_mul_qBifPoly_two_mul (n : ℕ) :
    (2 - X) * qBifPoly (2 * n) = (2 + X) * pBifPoly (2 * n) := by
  rw [qBifPoly_two_mul, pBifPoly_two_mul]; ring
/-- Real quotient identity `q_{2n}(A λ) / (2 + A λ) = p_{2n}(A λ) / (2 - A λ)` away from `±2`. -/
theorem eval_qBifPoly_two_mul_div (n : ℕ) {A lam : ℝ} (hpos : 2 + A * lam ≠ 0)
    (hneg : 2 - A * lam ≠ 0) : (qBifPoly (2 * n)).eval (A * lam) / (2 + A * lam) =
      (pBifPoly (2 * n)).eval (A * lam) / (2 - A * lam) := by
  rw [qBifPoly_two_mul, pBifPoly_two_mul]
  simp only [eval_mul, eval_add, eval_sub, eval_ofNat, eval_X]
  rw [mul_div_cancel_left₀ _ hpos, mul_div_cancel_left₀ _ hneg]
/-- Three-term recurrence `q_n(X) = (2 + (-1)^n X) q_{n-1}(X) - q_{n-2}(X)` for all `n ≥ 2`. -/
theorem qBifPoly_rec {n : ℕ} (hn : 2 ≤ n) :
    qBifPoly n = (2 + (-1 : ℝ[X]) ^ n * X) * qBifPoly (n - 1) - qBifPoly (n - 2) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩ <;>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  · rw [Even.neg_one_pow ⟨m + 1, by omega⟩, one_mul, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      show 2 * (m + 1) - 2 = 2 * m by omega, qBifPoly_two_mul (m + 1), qBifPoly_two_mul m,
      qBifPoly_two_mul_add_one, pBifPoly_two_mul_add_one, pEvenDiv_succ]; ring
  · rw [Odd.neg_one_pow ⟨m + 1, by omega⟩, show 2 * (m + 1) + 1 - 1 = 2 * (m + 1) by omega,
      show 2 * (m + 1) + 1 - 2 = 2 * m + 1 by omega, qBifPoly_two_mul_add_one,
      qBifPoly_two_mul_add_one, pBifPoly_two_mul_add_one, pBifPoly_two_mul_add_one,
      qBifPoly_two_mul, pOdd_succ]; ring
/-- Three-term recurrence `p_n(X) = (2 - (-1)^n X) p_{n-1}(X) - p_{n-2}(X)` for all `n ≥ 2`. -/
theorem pBifPoly_rec {n : ℕ} (hn : 2 ≤ n) :
    pBifPoly n = (2 - (-1 : ℝ[X]) ^ n * X) * pBifPoly (n - 1) - pBifPoly (n - 2) := by
  have hcomp (m : ℕ) : (qBifPoly m).comp (-X) = pBifPoly m := by
    rw [qBifPoly, Polynomial.comp_assoc, neg_comp, X_comp, neg_neg, comp_X]
  simpa [sub_comp, mul_comp, add_comp, pow_comp, neg_comp, X_comp, hcomp, sub_eq_add_neg] using
    congrArg (fun p : ℝ[X] ↦ p.comp (-X)) (qBifPoly_rec hn)
private lemma two_cos_mul_sin_sub (θ α : ℝ) : 2 * cos θ * sin α - sin (α - θ) = sin (α + θ) := by
  rw [sin_add, sin_sub]; ring
private lemma pEvenDiv_and_pOdd_eval_two_mul_sin (k : ℕ) (θ : ℝ) :
    2 * sin θ * cos θ * (pEvenDiv k).eval (2 * sin θ) = sin ((2 * k : ℝ) * θ) ∧
      sin θ * (pOdd k).eval (2 * sin θ) = sin ((2 * k + 1 : ℝ) * θ) := by
  induction k with | zero => simp | succ k ih =>
    have hd : 2 * sin θ * cos θ * (pEvenDiv (k + 1)).eval (2 * sin θ) =
        sin ((2 * (k + 1 : ℕ) : ℝ) * θ) := by
      rw [pEvenDiv_succ, eval_sub, mul_sub, show 2 * sin θ * cos θ * (pOdd k).eval (2 * sin θ) =
        2 * cos θ * (sin θ * (pOdd k).eval (2 * sin θ)) by ring, ih.2, ih.1,
        show (2 * k : ℝ) * θ = ((2 * k + 1 : ℝ) * θ) - θ by ring, two_cos_mul_sin_sub]
      exact congrArg sin (by push_cast; ring)
    refine ⟨hd, ?_⟩
    rw [pOdd_succ, eval_sub, eval_mul, eval_sub, eval_ofNat, eval_pow, eval_X,
      show 4 - (2 * sin θ) ^ 2 = 4 * cos θ ^ 2 by nlinarith [sin_sq_add_cos_sq θ], mul_sub,
      show sin θ * (4 * cos θ ^ 2 * (pEvenDiv (k + 1)).eval (2 * sin θ)) =
        2 * cos θ * (2 * sin θ * cos θ * (pEvenDiv (k + 1)).eval (2 * sin θ)) by ring, hd, ih.2,
      show (2 * k + 1 : ℝ) * θ = ((2 * (k + 1 : ℕ) : ℝ) * θ) - θ by push_cast; ring,
      two_cos_mul_sin_sub]
    exact congrArg sin (by push_cast; ring)
/-- Chebyshev-type trigonometric identity for `pEvenDiv k` at `2 sin θ`. -/
theorem pEvenDiv_eval_two_mul_sin (k : ℕ) (θ : ℝ) :
    2 * sin θ * cos θ * (pEvenDiv k).eval (2 * sin θ) = sin ((2 * k : ℝ) * θ) :=
  (pEvenDiv_and_pOdd_eval_two_mul_sin k θ).1
/-- Chebyshev-type trigonometric identity for `pOdd k` at `2 sin θ`. -/
theorem pOdd_eval_two_mul_sin (k : ℕ) (θ : ℝ) :
    sin θ * (pOdd k).eval (2 * sin θ) = sin ((2 * k + 1 : ℝ) * θ) :=
  (pEvenDiv_and_pOdd_eval_two_mul_sin k θ).2
@[simp] theorem eval_zero_pBifPoly (n : ℕ) : (pBifPoly n).eval 0 = n := by
  have hs (j : ℕ) (x : ℝ) : expIterE j 0 x = 1 := by
    rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩ <;>
      [rw [expIterE_two_mul]; rw [expIterE_two_mul_add_one]] <;> simp
  have h : phiSubharm n 0 = fun x ↦ (n : ℝ) * (x - 1) := by
    funext x; simp only [phiSubharm, hs, mul_one, sum_const, card_range, nsmul_eq_mul]
  exact (h ▸ hasDerivAt_phiSubharm_one n 0).unique
    (by simpa using ((hasDerivAt_id' (1 : ℝ)).sub_const 1).const_mul (n : ℝ))
theorem pBifPoly_ne_zero {n : ℕ} (hn : 1 ≤ n) : pBifPoly n ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun p ↦ p.eval 0) h; simp at h0; omega
theorem qBifPoly_ne_zero {n : ℕ} (hn : 1 ≤ n) : qBifPoly n ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun p ↦ p.eval 0) h; simp at h0; omega
private lemma natDegree_pEvenDiv_and_pOdd_le (k : ℕ) :
    (k = 0 ∨ (pEvenDiv k).natDegree ≤ 2 * k - 2) ∧ (pOdd k).natDegree ≤ 2 * k := by
  induction k with | zero => simp | succ k ih =>
    have hd : (pEvenDiv (k + 1)).natDegree ≤ 2 * (k + 1) - 2 := by
      rw [pEvenDiv_succ]; rcases ih.1 with rfl | h1
      · exact (natDegree_sub_le _ _).trans (max_le (ih.2.trans (by omega)) (by simp))
      · exact (natDegree_sub_le _ _).trans (max_le (ih.2.trans (by omega)) (h1.trans (by omega)))
    have h4 : ((4 : ℝ[X]) - X ^ 2).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    exact ⟨Or.inr hd, pOdd_succ k ▸ (natDegree_sub_le _ _).trans
      (max_le (natDegree_mul_le.trans ((add_le_add h4 hd).trans (by omega)))
        (ih.2.trans (by omega)))⟩
private lemma natDegree_pBifPoly_le {n : ℕ} (hn : 1 ≤ n) : (pBifPoly n).natDegree ≤ n - 1 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h2 : ((2 : ℝ[X]) - X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have hd := (natDegree_pEvenDiv_and_pOdd_le k).1.resolve_left (by omega)
    exact pBifPoly_two_mul k ▸ natDegree_mul_le.trans ((add_le_add h2 hd).trans (by omega))
  · simpa using (natDegree_pEvenDiv_and_pOdd_le k).2
/-- Explicit `Finset` of `n - 1` real roots of `pBifPoly n`. -/
noncomputable def pBifRootFinset (n : ℕ) : Finset ℝ :=
  ((Finset.Icc (-(((n - 1) / 2 : ℕ) : ℤ)) (((n / 2 : ℕ) : ℤ))).erase 0).image
    fun j : ℤ ↦ 2 * sin ((j : ℝ) * π / (n : ℝ))
private lemma mem_pBifIndex_iff {n : ℕ} (hn : 1 ≤ n) {j : ℤ} :
    j ∈ (Finset.Icc (-(((n - 1) / 2 : ℕ) : ℤ)) (((n / 2 : ℕ) : ℤ))).erase 0 ↔
      j ≠ 0 ∧ -(n : ℤ) < 2 * j ∧ 2 * j ≤ (n : ℤ) := by
  simp only [Finset.mem_erase, Finset.mem_Icc]; omega
private lemma card_pBifRootFinset {n : ℕ} (hn : 1 ≤ n) : (pBifRootFinset n).card = n - 1 := by
  unfold pBifRootFinset
  set I := Finset.Icc (-(((n - 1) / 2 : ℕ) : ℤ)) (((n / 2 : ℕ) : ℤ))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hm {j : ℤ} (hj : j ∈ I.erase 0) : (j : ℝ) * π / n ∈ Icc (-(π / 2)) (π / 2) := by
    obtain ⟨_, hl, hu⟩ := (mem_pBifIndex_iff hn).mp hj
    exact ⟨(le_div_iff₀ hn_pos).mpr
        (by nlinarith [pi_pos, (show -(n : ℝ) < 2 * j by exact_mod_cast hl)]),
      (div_le_iff₀ hn_pos).mpr (by nlinarith [pi_pos, (show 2 * (j : ℝ) ≤ n by exact_mod_cast hu)])⟩
  have hinj : InjOn (fun j : ℤ ↦ 2 * sin ((j : ℝ) * π / (n : ℝ))) ↑(I.erase 0) :=
      fun j₁ h₁ j₂ h₂ h ↦ by
    have h' := congrArg (· * (n : ℝ) / π) (strictMonoOn_sin.injOn (hm h₁) (hm h₂) (by linarith))
    field_simp [hn_pos.ne', pi_ne_zero] at h'; exact_mod_cast (show (j₁ : ℝ) = j₂ by linarith)
  rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem
    (by simp only [I, Finset.mem_Icc]; omega), Int.card_Icc]; omega
private lemma eval_pBifPoly_eq_zero_of_mem {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : r ∈ pBifRootFinset n) : (pBifPoly n).eval r = 0 := by
  unfold pBifRootFinset at hr; rcases Finset.mem_image.mp hr with ⟨j, hj_mem, rfl⟩
  obtain ⟨hj0, hjl, hju⟩ := (mem_pBifIndex_iff hn).mp hj_mem
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set θ := (j : ℝ) * π / n
  have hsin_nθ : sin ((n : ℝ) * θ) = 0 := by
    rw [show (n : ℝ) * θ = (j : ℝ) * π by dsimp [θ]; field_simp [hn_pos.ne']]
    exact sin_int_mul_pi j
  have hθ_gt : -(π / 2) < θ := (lt_div_iff₀ hn_pos).mpr
    (by nlinarith [pi_pos, (show -(n : ℝ) < 2 * j by exact_mod_cast hjl)])
  have hθ_ne : θ ≠ 0 := div_ne_zero (mul_ne_zero (by exact_mod_cast hj0) pi_ne_zero) hn_pos.ne'
  have hsin_ne (hθ_lt : θ < π / 2) : sin θ ≠ 0 := fun hs ↦ hθ_ne <| strictMonoOn_sin.injOn
    ⟨hθ_gt.le, hθ_lt.le⟩ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (by simpa using hs)
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rcases lt_or_eq_of_le hju with hlt | heq
    · have hθ_lt : θ < π / 2 := (div_lt_iff₀ hn_pos).mpr
        (by nlinarith [pi_pos, (show 2 * (j : ℝ) < (2 * k : ℕ) by exact_mod_cast hlt)])
      have hev := pEvenDiv_eval_two_mul_sin k θ
      rw [show (2 * k : ℝ) * θ = ((2 * k : ℕ) : ℝ) * θ by push_cast; rfl, hsin_nθ] at hev
      simp [(mul_eq_zero.mp hev).resolve_left (mul_ne_zero
        (mul_ne_zero two_ne_zero (hsin_ne hθ_lt)) (cos_pos_of_mem_Ioo ⟨hθ_gt, hθ_lt⟩).ne')]
    · have : 2 * (j : ℝ) = ((2 * k : ℕ) : ℝ) := by exact_mod_cast heq
      rw [show θ = π / 2 by dsimp [θ]; field_simp [hn_pos.ne']; linarith, sin_pi_div_two]; simp
  · have hlt : 2 * (j : ℝ) < (2 * k + 1 : ℕ) := by exact_mod_cast (by omega : 2 * j < 2 * k + 1)
    have hod := pOdd_eval_two_mul_sin k θ
    rw [show (2 * k + 1 : ℝ) * θ = ((2 * k + 1 : ℕ) : ℝ) * θ by push_cast; rfl, hsin_nθ] at hod
    simp [(mul_eq_zero.mp hod).resolve_left (hsin_ne ((div_lt_iff₀ hn_pos).mpr
      (by nlinarith [pi_pos])))]
private lemma pBifRootFinset_eq_roots {n : ℕ} (hn : 1 ≤ n) :
    pBifRootFinset n = (pBifPoly n).roots.toFinset :=
  Finset.eq_of_subset_of_card_le (fun _ hr ↦ Multiset.mem_toFinset.mpr
    ((mem_roots (pBifPoly_ne_zero hn)).mpr (eval_pBifPoly_eq_zero_of_mem hn hr))) <|
    (card_pBifRootFinset hn).symm ▸ (Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans (natDegree_pBifPoly_le hn))
/-- Exact degree `(pBifPoly n).natDegree = n - 1` for all `n ≥ 1`. -/
@[simp] theorem natDegree_pBifPoly {n : ℕ} (hn : 1 ≤ n) : (pBifPoly n).natDegree = n - 1 :=
  le_antisymm (natDegree_pBifPoly_le hn) <| (card_pBifRootFinset hn).symm.trans_le <|
    (pBifRootFinset_eq_roots hn ▸ Multiset.toFinset_card_le _).trans (card_roots' _)
/-- Exact degree `(qBifPoly n).natDegree = n - 1` for all `n ≥ 1`. -/
@[simp] theorem natDegree_qBifPoly {n : ℕ} (hn : 1 ≤ n) : (qBifPoly n).natDegree = n - 1 := by
  rw [qBifPoly, natDegree_comp, natDegree_pBifPoly hn, natDegree_neg, natDegree_X, mul_one]
/-- Complete characterization of the real roots of `pBifPoly n` (`n ≥ 1`). -/
theorem eval_pBifPoly_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {r : ℝ} :
    (pBifPoly n).eval r = 0 ↔ ∃ j : ℤ, j ≠ 0 ∧ -(n : ℤ) < 2 * j ∧ 2 * j ≤ (n : ℤ) ∧
      r = 2 * sin ((j : ℝ) * π / (n : ℝ)) := by
  rw [← IsRoot.def, ← mem_roots (pBifPoly_ne_zero hn), ← Multiset.mem_toFinset,
    ← pBifRootFinset_eq_roots hn, pBifRootFinset, Finset.mem_image]
  exact ⟨fun ⟨j, hj, hr⟩ ↦
      let ⟨h1, h2, h3⟩ := (mem_pBifIndex_iff hn).mp hj; ⟨j, h1, h2, h3, hr.symm⟩,
    fun ⟨j, h1, h2, h3, hr⟩ ↦ ⟨j, (mem_pBifIndex_iff hn).mpr ⟨h1, h2, h3⟩, hr.symm⟩⟩
/-- Exact cardinality `{r : ℝ | (pBifPoly n).eval r = 0}.ncard = n - 1` for `n ≥ 1`. -/
theorem ncard_roots_pBifPoly {n : ℕ} (hn : 1 ≤ n) :
    {r : ℝ | (pBifPoly n).eval r = 0}.ncard = n - 1 := by
  have heq : {r : ℝ | (pBifPoly n).eval r = 0} = ↑(pBifRootFinset n) := by
    ext r; simp only [Set.mem_ofPred_eq, Finset.mem_coe, pBifRootFinset_eq_roots hn,
      Multiset.mem_toFinset, mem_roots (pBifPoly_ne_zero hn), IsRoot.def]
  rw [heq, Set.ncard_coe_finset, card_pBifRootFinset hn]
/-- Exact cardinality `{r : ℝ | (qBifPoly n).eval r = 0}.ncard = n - 1` for `n ≥ 1`. -/
theorem ncard_roots_qBifPoly {n : ℕ} (hn : 1 ≤ n) :
    {r : ℝ | (qBifPoly n).eval r = 0}.ncard = n - 1 := by
  have himg : {r : ℝ | (qBifPoly n).eval r = 0} = Neg.neg '' {r : ℝ | (pBifPoly n).eval r = 0} :=
    Set.ext fun r ↦ ⟨fun h ↦ ⟨-r, by simpa using h, neg_neg r⟩,
      fun ⟨s, hs, hrs⟩ ↦ by simpa [← hrs] using hs⟩
  rw [himg, Set.ncard_image_of_injective _ neg_injective, ncard_roots_pBifPoly hn]

end Papers.arxiv_2212_11280
