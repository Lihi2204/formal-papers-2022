module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Barbara Martinucci,
   Serena Spina, "Continuous-time multi-type Ehrenfest model and related Ornstein-Uhlenbeck
   diffusion on a star graph", arXiv:2201.03977v1, https://arxiv.org/abs/2201.03977, DOI:
   https://doi.org/10.1002/mma.8123. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Spectral Polynomial and Partial Fractions (`arXiv:2201.03977v1`, Section 3 & Appendix A)

This module formalizes the spectral polynomials $P(x)$ and $Q(x)$ arising from the Laplace
transform of $p(0, t)$ in the symmetric ($\lambda = \mu$) multi-type Ehrenfest model, proves
that $P(x)$ has one root equal to $0$ and $N$ distinct negative simple roots via sign-alternating
interlacing and the intermediate value theorem, establishes the exact partial fraction
decomposition of $2 Q(\eta) / P(\eta)$, proves the Gamma-ratio identity linking
$2 Q(\eta) / P(\eta)$ to the symmetric Laplace transform expression, and provides a
counterexample and repair for the missing factor of $2$ in the product expression for $\beta_k$.

## Main declarations

* `Papers.arxiv_2201_03977.polyQ`, `Papers.arxiv_2201_03977.polyQEven`,
  `Papers.arxiv_2201_03977.polyH`, `Papers.arxiv_2201_03977.polyP`:
  the polynomials $Q(x) = \prod_{r=0}^{N-1} (x + 2\mu(2r + 1))$,
  $Q_{\mathrm{even}}(x) = \prod_{r=0}^{N-1} (x + 2\mu(2r + 2))$,
  $H(x) = Q(x) + Q_{\mathrm{even}}(x)$, and $P(x) = x H(x)$, with degree and leading-coefficient
  lemmas.
* `Papers.arxiv_2201_03977.polyPRoots`, `Papers.arxiv_2201_03977.polyPRoots_zero`,
  `Papers.arxiv_2201_03977.polyPRoots_succ_neg`,
  `Papers.arxiv_2201_03977.polyPRoots_strictAnti`,
  `Papers.arxiv_2201_03977.isRoot_polyP_polyPRoots`,
  `Papers.arxiv_2201_03977.isRoot_polyP_iff`,
  `Papers.arxiv_2201_03977.polyP_eq_two_mul_prod`,
  `Papers.arxiv_2201_03977.abs_polyPRoots_ne_two_mu_mul_nat`:
  the strictly decreasing sequence of $N + 1$ simple roots $0 = \alpha_0 > \alpha_1 > \dots >
  \alpha_N$ of $P(x)$ (0-indexed on `Fin (N + 1)`), complete root characterization, and
  non-resonance with $-2 \mu m$.
* `Papers.arxiv_2201_03977.polyPResidueDenom`,
  `Papers.arxiv_2201_03977.tendsto_polyP_div_sub_eq_polyPResidueDenom`,
  `Papers.arxiv_2201_03977.polyPResidueDenom_eq_two_mul_prod`,
  `Papers.arxiv_2201_03977.exists_tendsto_polyP_div_sub_ne_prod`:
  residue denominator $\beta_k = P'(\alpha_k) = \lim_{\eta \to \alpha_k} \frac{P(\eta)}{\eta -
  \alpha_k} = 2 \prod_{s \ne k} (\alpha_k - \alpha_s)$ and counterexample to the unscaled product.
* `Papers.arxiv_2201_03977.two_mul_polyQ_div_polyP_eq_sum`:
  partial fraction decomposition
  $\frac{2 Q(\eta)}{P(\eta)} = \sum_k \frac{2 Q(\alpha_k)}{\beta_k (\eta - \alpha_k)}$.
* `Papers.arxiv_2201_03977.two_mul_polyQ_zero_div_polyPResidueDenom_zero`,
  `Papers.arxiv_2201_03977.two_mul_choose_div_eq_gamma`,
  `Papers.arxiv_2201_03977.two_mul_polyQ_div_polyP_eq_gamma`:
  residue evaluation at $\alpha_0 = 0$ and Gamma-ratio bridge.

## Source correspondence

Corresponds to `paper_arxiv.tex` (`arXiv:2201.03977v1`), Section 3
(lines 694–776) and Appendix A (lines 2274–2614):

* , : `polyP`, `polyQ`, `eval_polyP`, `eval_polyQ`.
* : `polyPRoots`, `polyPRoots_zero`, `polyPRoots_succ_neg`,
  `polyPRoots_strictAnti`, `isRoot_polyP_polyPRoots`, `isRoot_polyP_iff`,
  `polyP_eq_two_mul_prod`.
* : `two_mul_polyQ_zero_div_polyPResidueDenom_zero`,
  `two_mul_choose_div_eq_gamma`.
* : `polyPResidueDenom`, `tendsto_polyP_div_sub_eq_polyPResidueDenom`,
  `polyPResidueDenom_eq_two_mul_prod`, `exists_tendsto_polyP_div_sub_ne_prod`.

## Formalization Notes

* In Eq.  (lines 744–748), the second equality writes
  $\lim_{\eta \to \alpha_k} \frac{P(\eta)}{\eta - \alpha_k}
  = \prod_{s \ne k} (\alpha_k - \alpha_s)$.
  Because $P(x)$ has leading coefficient $2$, the limit equals
  $2 \prod_{s \ne k} (\alpha_k - \alpha_s)$; see `exists_tendsto_polyP_div_sub_ne_prod` and
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_03977

open Polynomial Filter Set
open scoped BigOperators Topology Nat

/-! ### 1. Spectral polynomials $Q(x)$, $Q_{\mathrm{even}}(x)$, $H(x)$, and $P(x)$ -/

section Polynomials

/-- Odd-shift polynomial $Q(x) = \prod_{r=0}^{N-1} (x + 2 \mu (2 r + 1))$. -/
def polyQ (N : ℕ) (mu : ℝ) : Polynomial ℝ :=
  ∏ r ∈ Finset.range N, (X + C (2 * mu * (2 * (r : ℝ) + 1)))

/-- Even-shift polynomial $Q_{\mathrm{even}}(x) = \prod_{r=0}^{N-1} (x + 2 \mu (2 r + 2))$. -/
def polyQEven (N : ℕ) (mu : ℝ) : Polynomial ℝ :=
  ∏ r ∈ Finset.range N, (X + C (2 * mu * (2 * (r : ℝ) + 2)))

/-- Reduced spectral polynomial $H(x) = Q(x) + Q_{\mathrm{even}}(x)$ of degree $N$. -/
def polyH (N : ℕ) (mu : ℝ) : Polynomial ℝ :=
  polyQ N mu + polyQEven N mu

/-- Spectral polynomial $P(x) = x (Q(x) + Q_{\mathrm{even}}(x))$ of degree $N + 1$. -/
def polyP (N : ℕ) (mu : ℝ) : Polynomial ℝ :=
  X * polyH N mu

/-- Definitional expansion of `polyQ`. -/
theorem polyQ_def (N : ℕ) (mu : ℝ) :
    polyQ N mu = ∏ r ∈ Finset.range N, (X + C (2 * mu * (2 * (r : ℝ) + 1))) := by rfl

/-- Definitional expansion of `polyQEven`. -/
theorem polyQEven_def (N : ℕ) (mu : ℝ) :
    polyQEven N mu = ∏ r ∈ Finset.range N, (X + C (2 * mu * (2 * (r : ℝ) + 2))) := by rfl

/-- Definitional expansion of `polyH`. -/
theorem polyH_def (N : ℕ) (mu : ℝ) :
    polyH N mu = polyQ N mu + polyQEven N mu := by rfl

/-- Definitional expansion of `polyP`. -/
theorem polyP_def (N : ℕ) (mu : ℝ) :
    polyP N mu = X * polyH N mu := by rfl

/-- Pointwise evaluation of `polyQ`. -/
@[simp, grind =]
theorem eval_polyQ (N : ℕ) (mu x : ℝ) :
    (polyQ N mu).eval x = ∏ r ∈ Finset.range N, (x + 2 * mu * (2 * (r : ℝ) + 1)) := by
  simp [polyQ, eval_prod]

/-- Pointwise evaluation of `polyQEven`. -/
@[simp, grind =]
theorem eval_polyQEven (N : ℕ) (mu x : ℝ) :
    (polyQEven N mu).eval x = ∏ r ∈ Finset.range N, (x + 2 * mu * (2 * (r : ℝ) + 2)) := by
  simp [polyQEven, eval_prod]

/-- Pointwise evaluation of `polyH`. -/
@[simp, grind =]
theorem eval_polyH (N : ℕ) (mu x : ℝ) :
    (polyH N mu).eval x = (polyQ N mu).eval x + (polyQEven N mu).eval x := by
  simp [polyH]

/-- Pointwise evaluation of `polyP`. -/
@[simp, grind =]
theorem eval_polyP (N : ℕ) (mu x : ℝ) :
    (polyP N mu).eval x =
      x * ((∏ r ∈ Finset.range N, (x + 2 * mu * (2 * (r : ℝ) + 1))) +
        ∏ r ∈ Finset.range N, (x + 2 * mu * (2 * (r : ℝ) + 2))) := by
  simp [polyP, polyH]

/-- `polyQ N mu` is monic. -/
theorem monic_polyQ (N : ℕ) (mu : ℝ) : (polyQ N mu).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _

/-- `polyQEven N mu` is monic. -/
theorem monic_polyQEven (N : ℕ) (mu : ℝ) : (polyQEven N mu).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _

/-- `polyQ N mu` has degree `N`. -/
@[simp]
theorem natDegree_polyQ (N : ℕ) (mu : ℝ) : (polyQ N mu).natDegree = N := by
  rw [polyQ, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _,
    Finset.sum_congr rfl fun _ _ ↦ natDegree_X_add_C _]
  simp

/-- `polyQEven N mu` has degree `N`. -/
@[simp]
theorem natDegree_polyQEven (N : ℕ) (mu : ℝ) : (polyQEven N mu).natDegree = N := by
  rw [polyQEven, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _,
    Finset.sum_congr rfl fun _ _ ↦ natDegree_X_add_C _]
  simp

/-- `polyH N mu` has degree `N`. -/
theorem natDegree_polyH (N : ℕ) (mu : ℝ) : (polyH N mu).natDegree = N := by
  have hle : (polyH N mu).natDegree ≤ N := by
    calc (polyQ N mu + polyQEven N mu).natDegree
        ≤ max (polyQ N mu).natDegree (polyQEven N mu).natDegree := natDegree_add_le _ _
      _ = N := by simp
  have hcoeff : (polyH N mu).coeff N = 2 := by
    rw [polyH, coeff_add]
    have h1 : (polyQ N mu).coeff N = 1 := by
      simpa [leadingCoeff, natDegree_polyQ] using (monic_polyQ N mu).leadingCoeff
    have h2 : (polyQEven N mu).coeff N = 1 := by
      simpa [leadingCoeff, natDegree_polyQEven] using (monic_polyQEven N mu).leadingCoeff
    linarith
  have hge : N ≤ (polyH N mu).natDegree := le_natDegree_of_ne_zero (by rw [hcoeff]; norm_num)
  omega

/-- Leading coefficient of `polyH N mu` equals `2`. -/
@[simp]
theorem leadingCoeff_polyH (N : ℕ) (mu : ℝ) : (polyH N mu).leadingCoeff = 2 := by
  rw [leadingCoeff, natDegree_polyH, polyH, coeff_add]
  have h1 : (polyQ N mu).coeff N = 1 := by
    simpa [leadingCoeff, natDegree_polyQ] using (monic_polyQ N mu).leadingCoeff
  have h2 : (polyQEven N mu).coeff N = 1 := by
    simpa [leadingCoeff, natDegree_polyQEven] using (monic_polyQEven N mu).leadingCoeff
  linarith

/-- `polyH N mu` is nonzero. -/
theorem polyH_ne_zero (N : ℕ) (mu : ℝ) : polyH N mu ≠ 0 := by
  intro h
  have := leadingCoeff_polyH N mu
  rw [h, leadingCoeff_zero] at this
  norm_num at this

/-- `polyP N mu` has degree `N + 1`. -/
@[simp]
theorem natDegree_polyP (N : ℕ) (mu : ℝ) : (polyP N mu).natDegree = N + 1 := by
  rw [polyP, natDegree_X_mul (polyH_ne_zero N mu), natDegree_polyH]

/-- Leading coefficient of `polyP N mu` equals `2`. -/
@[simp]
theorem leadingCoeff_polyP (N : ℕ) (mu : ℝ) : (polyP N mu).leadingCoeff = 2 := by
  rw [polyP, leadingCoeff_mul, leadingCoeff_X, one_mul, leadingCoeff_polyH]

/-- `polyP N mu` is nonzero. -/
theorem polyP_ne_zero (N : ℕ) (mu : ℝ) : polyP N mu ≠ 0 := by
  intro h
  have := leadingCoeff_polyP N mu
  rw [h, leadingCoeff_zero] at this
  norm_num at this

/-- For $\mu > 0$ and $x > 0$, $P(x) > 0$. -/
theorem polyP_eval_pos_of_pos {N : ℕ} {mu x : ℝ} (hmu : 0 < mu) (hx : 0 < x) :
    0 < (polyP N mu).eval x := by
  rw [eval_polyP]
  refine mul_pos hx (add_pos ?_ ?_)
  · exact Finset.prod_pos fun r _ ↦ by positivity
  · exact Finset.prod_pos fun r _ ↦ by positivity

end Polynomials

/-! ### 2. Interlacing negative simple roots of $P(x)$ -/

section RootInterlacing

private lemma prod_neg_one_mul_pos {N : ℕ} (k : Fin N) (f : ℕ → ℝ)
    (hneg : ∀ r ∈ Finset.range N, r < k.val → f r < 0)
    (hpos : ∀ r ∈ Finset.range N, k.val ≤ r → 0 < f r) :
    0 < (-1 : ℝ) ^ k.val * ∏ r ∈ Finset.range N, f r := by
  have hsplit : Finset.range N = Finset.range k.val ∪ Finset.Ico k.val N := by
    ext r
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range k.val) (Finset.Ico k.val N) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2
    omega
  rw [hsplit, Finset.prod_union hdisj, ← mul_assoc]
  refine mul_pos ?_ (Finset.prod_pos fun r hr ↦ ?_)
  · have hcard : (-1 : ℝ) ^ k.val = ∏ _r ∈ Finset.range k.val, (-1 : ℝ) := by simp
    rw [hcard, ← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun r hr ↦ ?_
    have hrk : r < k.val := Finset.mem_range.mp hr
    have hrN : r ∈ Finset.range N := Finset.mem_range.mpr (lt_trans hrk k.isLt)
    linarith [hneg r hrN hrk]
  · simp only [Finset.mem_Ico] at hr
    exact hpos r (Finset.mem_range.mpr hr.2) hr.1

private lemma eval_polyH_odd_endpoint_sign {N : ℕ} {mu : ℝ} (hmu : 0 < mu) (k : Fin N) :
    0 < (-1 : ℝ) ^ k.val * (polyH N mu).eval (-(2 * mu * (2 * (k.val : ℝ) + 1))) := by
  rw [eval_polyH]
  have hQ0 : (polyQ N mu).eval (-(2 * mu * (2 * (k.val : ℝ) + 1))) = 0 := by
    rw [eval_polyQ]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr k.isLt) (by ring)
  rw [hQ0, zero_add, eval_polyQEven]
  refine prod_neg_one_mul_pos k _ ?_ ?_
  · intro r _ hrk
    have hrk' : (r : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hrk
    nlinarith
  · intro r _ hkr
    have hkr' : (k.val : ℝ) ≤ (r : ℝ) := by exact_mod_cast hkr
    nlinarith

private lemma eval_polyH_even_endpoint_sign {N : ℕ} {mu : ℝ} (hmu : 0 < mu) (k : Fin N) :
    (-1 : ℝ) ^ k.val * (polyH N mu).eval (-(2 * mu * (2 * (k.val : ℝ) + 2))) < 0 := by
  rw [eval_polyH]
  have hQE0 : (polyQEven N mu).eval (-(2 * mu * (2 * (k.val : ℝ) + 2))) = 0 := by
    rw [eval_polyQEven]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr k.isLt) (by ring)
  rw [hQE0, add_zero, eval_polyQ]
  have hsplit : Finset.range N = Finset.range (k.val + 1) ∪ Finset.Ico (k.val + 1) N := by
    ext r
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (k.val + 1)) (Finset.Ico (k.val + 1) N) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2
    omega
  have hpos_neg : 0 < (-1 : ℝ) ^ (k.val + 1) *
      ∏ r ∈ Finset.range N, (-(2 * mu * (2 * (k.val : ℝ) + 2)) + 2 * mu * (2 * (r : ℝ) + 1)) := by
    rw [hsplit, Finset.prod_union hdisj, ← mul_assoc]
    refine mul_pos ?_ (Finset.prod_pos fun r hr ↦ ?_)
    · have hcard : (-1 : ℝ) ^ (k.val + 1) = ∏ _r ∈ Finset.range (k.val + 1), (-1 : ℝ) := by simp
      rw [hcard, ← Finset.prod_mul_distrib]
      refine Finset.prod_pos fun r hr ↦ ?_
      have hrk : (r : ℝ) ≤ (k.val : ℝ) := by
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      nlinarith
    · simp only [Finset.mem_Ico] at hr
      have hkr : (k.val : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hr.1
      nlinarith
  rw [pow_succ] at hpos_neg
  linarith

/-- Sign-change existence of a root of `polyH N mu` inside each interlacing open interval
$(-2\mu(2k + 2), -2\mu(2k + 1))$ when $0 < \mu$. -/
theorem exists_root_polyH_mem_Ioo {N : ℕ} {mu : ℝ} (hmu : 0 < mu) (k : Fin N) :
    ∃ x ∈ Set.Ioo (-(2 * mu * (2 * (k.val : ℝ) + 2))) (-(2 * mu * (2 * (k.val : ℝ) + 1))),
      (polyH N mu).IsRoot x := by
  let a : ℝ := -(2 * mu * (2 * (k.val : ℝ) + 2))
  let b : ℝ := -(2 * mu * (2 * (k.val : ℝ) + 1))
  have hab : a < b := by dsimp [a, b]; nlinarith
  let f : ℝ → ℝ := fun x ↦ (-1 : ℝ) ^ k.val * (polyH N mu).eval x
  have hcont : ContinuousOn f (Set.Icc a b) := by
    have hpoly : Continuous fun x ↦ (polyH N mu).eval x :=
      continuous_iff_continuousAt.mpr fun x ↦ ((polyH N mu).hasDerivAt x).continuousAt
    exact (continuous_const.mul hpoly).continuousOn
  have hfa : f a < 0 := eval_polyH_even_endpoint_sign hmu k
  have hfb : 0 < f b := eval_polyH_odd_endpoint_sign hmu k
  have h0 : (0 : ℝ) ∈ Set.Ioo (f a) (f b) := ⟨hfa, hfb⟩
  obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_Ioo hab.le hcont h0
  refine ⟨x, hx_mem, ?_⟩
  rw [IsRoot]
  have hpow : (-1 : ℝ) ^ k.val ≠ 0 := by positivity
  exact (mul_eq_zero.mp hfx).resolve_left hpow

/-- The strictly decreasing sequence of $N + 1$ simple roots of `polyP N mu` for $0 < \mu$, with
$\alpha_0 = 0$ and $\alpha_{k+1} \in (-2\mu(2k + 2), -2\mu(2k + 1))$ for $k \in \mathrm{Fin}\,N$;
defined to be `0` when $\mu \le 0$. -/
def polyPRoots (N : ℕ) (mu : ℝ) : Fin (N + 1) → ℝ :=
  if hmu : 0 < mu then
    Fin.cases 0 (fun k : Fin N ↦ Classical.choose (exists_root_polyH_mem_Ioo hmu k))
  else
    0

/-- The index-$0$ root of `polyP N mu` is `0`. -/
@[simp, grind =]
theorem polyPRoots_zero {N : ℕ} {mu : ℝ} (hmu : 0 < mu) :
    polyPRoots N mu 0 = 0 := by
  simp [polyPRoots, hmu]

/-- Each negative root $\alpha_{k+1}$ lies strictly inside the open interval
$(-2\mu(2k + 2), -2\mu(2k + 1))$ when $0 < \mu$. -/
theorem polyPRoots_succ_mem_Ioo {N : ℕ} {mu : ℝ} (hmu : 0 < mu) (k : Fin N) :
    polyPRoots N mu k.succ ∈
      Set.Ioo (-(2 * mu * (2 * (k.val : ℝ) + 2))) (-(2 * mu * (2 * (k.val : ℝ) + 1))) := by
  simp only [polyPRoots, hmu, ↓reduceDIte, Fin.cases_succ]
  exact (Classical.choose_spec (exists_root_polyH_mem_Ioo hmu k)).1

/-- Each successor root $\alpha_{k+1}$ is a root of `polyH N mu` when $0 < \mu$. -/
theorem isRoot_polyH_polyPRoots_succ {N : ℕ} {mu : ℝ} (hmu : 0 < mu) (k : Fin N) :
    (polyH N mu).IsRoot (polyPRoots N mu k.succ) := by
  simp only [polyPRoots, hmu, ↓reduceDIte, Fin.cases_succ]
  exact (Classical.choose_spec (exists_root_polyH_mem_Ioo hmu k)).2

/-- Each successor root $\alpha_{k+1}$ is strictly negative when $0 < \mu$. -/
theorem polyPRoots_succ_neg {N : ℕ} {mu : ℝ} (hmu : 0 < mu) (k : Fin N) :
    polyPRoots N mu k.succ < 0 := by
  have h := (polyPRoots_succ_mem_Ioo hmu k).2
  have hk : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Every root $\alpha_k$ satisfies $\alpha_k \le 0$ when $0 < \mu$. -/
theorem polyPRoots_nonpos {N : ℕ} {mu : ℝ} (hmu : 0 < mu) (k : Fin (N + 1)) :
    polyPRoots N mu k ≤ 0 := by
  refine Fin.cases ?_ (fun j ↦ (polyPRoots_succ_neg hmu j).le) k
  rw [polyPRoots_zero hmu]

/-- The roots $0 = \alpha_0 > \alpha_1 > \dots > \alpha_N$ form a strictly decreasing sequence
when $0 < \mu$. -/
theorem polyPRoots_strictAnti {N : ℕ} {mu : ℝ} (hmu : 0 < mu) :
    StrictAnti (polyPRoots N mu) := by
  intro i j hij
  refine Fin.cases (motive := fun x ↦ x < j → polyPRoots N mu j < polyPRoots N mu x)
    ?_ (fun i' hlt ↦ ?_) i hij
  · intro h0j
    refine Fin.cases
      (motive := fun y ↦ (0 : Fin (N + 1)) < y → polyPRoots N mu y < polyPRoots N mu 0)
      (fun h ↦ absurd h (lt_irrefl _)) (fun j' _ ↦ ?_) j h0j
    rw [polyPRoots_zero hmu]
    exact polyPRoots_succ_neg hmu j'
  · refine Fin.cases
      (motive := fun y ↦ i'.succ < y → polyPRoots N mu y < polyPRoots N mu i'.succ)
      (fun h ↦ absurd h (Fin.not_lt_zero _)) (fun j' hlt' ↦ ?_) j hlt
    have hval : i'.val < j'.val := Fin.succ_lt_succ_iff.mp hlt'
    have hi := (polyPRoots_succ_mem_Ioo hmu i').1
    have hj := (polyPRoots_succ_mem_Ioo hmu j').2
    have hle : (i'.val : ℝ) + 1 ≤ (j'.val : ℝ) := by exact_mod_cast hval
    nlinarith

/-- The $N + 1$ roots `polyPRoots N mu` are pairwise distinct when $0 < \mu$. -/
theorem polyPRoots_injective {N : ℕ} {mu : ℝ} (hmu : 0 < mu) :
    Function.Injective (polyPRoots N mu) :=
  (polyPRoots_strictAnti hmu).injective

/-- Every `polyPRoots N mu k` is a root of `polyP N mu` when $0 < \mu$. -/
theorem isRoot_polyP_polyPRoots {N : ℕ} {mu : ℝ} (hmu : 0 < mu) (k : Fin (N + 1)) :
    (polyP N mu).IsRoot (polyPRoots N mu k) := by
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · rw [polyPRoots_zero hmu, IsRoot, eval_polyP, zero_mul]
  · rw [IsRoot, polyP, eval_mul, (isRoot_polyH_polyPRoots_succ hmu j).eq_zero, mul_zero]

/-- Complete linear factorization $P(x) = 2 \prod_{s=0}^N (x - \alpha_s)$ when $0 < \mu$. -/
theorem polyP_eq_two_mul_prod {N : ℕ} {mu : ℝ} (hmu : 0 < mu) :
    polyP N mu = C 2 * ∏ s : Fin (N + 1), (X - C (polyPRoots N mu s)) := by
  let G : Polynomial ℝ := ∏ s : Fin (N + 1), (X - C (polyPRoots N mu s))
  have hG_monic : G.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hG_deg : G.natDegree = N + 1 := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
    simp
  have hdvd : G ∣ polyP N mu := by
    refine Finset.prod_dvd_of_coprime ?_ fun s _ ↦
      dvd_iff_isRoot.mpr (isRoot_polyP_polyPRoots hmu s)
    intro s _ t _ hst
    exact pairwise_coprime_X_sub_C (polyPRoots_injective hmu) hst
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact polyP_ne_zero N mu hq
  have hq_deg : q.natDegree = 0 := by
    have hdeg := congr_arg natDegree hq
    rw [natDegree_polyP, natDegree_mul hG_monic.ne_zero hq0, hG_deg] at hdeg
    omega
  have hq_eq : q = C q.leadingCoeff := by
    rw [leadingCoeff, hq_deg]
    exact eq_C_of_natDegree_eq_zero hq_deg
  have hlc := congr_arg leadingCoeff hq
  rw [leadingCoeff_polyP, leadingCoeff_mul, hG_monic.leadingCoeff, one_mul] at hlc
  rw [hq, hq_eq, ← hlc, mul_comm]

/-- Complete characterization of real roots of $P(x)$: when $0 < \mu$, `polyPRoots N mu`
enumerates all roots of `polyP N mu`. -/
theorem isRoot_polyP_iff {N : ℕ} {mu : ℝ} (hmu : 0 < mu) (x : ℝ) :
    (polyP N mu).IsRoot x ↔ ∃ k : Fin (N + 1), x = polyPRoots N mu k := by
  rw [IsRoot, polyP_eq_two_mul_prod hmu, eval_mul, eval_C, eval_prod]
  constructor
  · intro h
    have h0 : ∏ s : Fin (N + 1), (x - polyPRoots N mu s) = 0 := by
      have h2 : (2 : ℝ) ≠ 0 := by norm_num
      simpa [eval_sub, eval_X, eval_C] using (mul_eq_zero.mp h).resolve_left h2
    obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp h0
    exact ⟨k, sub_eq_zero.mp hk⟩
  · rintro ⟨k, rfl⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp), mul_zero]

/-- Non-resonance: when $0 < \mu$, no root $\alpha_k$ equals $-2\mu m$ for any integer $m \ge 1$. -/
theorem polyPRoots_ne_neg_two_mu_mul_nat {N : ℕ} {mu : ℝ} (hmu : 0 < mu)
    (k : Fin (N + 1)) {m : ℕ} (hm : 1 ≤ m) :
    polyPRoots N mu k ≠ -(2 * mu * (m : ℝ)) := by
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · rw [polyPRoots_zero hmu]
    have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  · intro heq
    have ⟨hlo, hhi⟩ := polyPRoots_succ_mem_Ioo hmu j
    rw [heq] at hlo hhi
    have h1 : (2 * j.val + 1 : ℝ) < (m : ℝ) := by nlinarith
    have h2 : (m : ℝ) < (2 * j.val + 2 : ℝ) := by nlinarith
    have h1n : 2 * j.val + 1 < m := by exact_mod_cast h1
    have h2n : m < 2 * j.val + 2 := by exact_mod_cast h2
    omega

/-- Non-resonance in absolute value: when $0 < \mu$, $|\alpha_k| \ne 2 \mu m$ for every positive
integer $m \ge 1$. -/
theorem abs_polyPRoots_ne_two_mu_mul_nat {N : ℕ} {mu : ℝ} (hmu : 0 < mu)
    (k : Fin (N + 1)) {m : ℕ} (hm : 1 ≤ m) :
    |polyPRoots N mu k| ≠ 2 * mu * (m : ℝ) := by
  rw [abs_of_nonpos (polyPRoots_nonpos hmu k)]
  intro h
  exact polyPRoots_ne_neg_two_mu_mul_nat hmu k hm (by linarith)

end RootInterlacing

/-! ### 3. Residue denominators $\beta_k$, counterexample, and partial fractions -/

section PartialFractions

/-- Residue denominator $\beta_k = P'(\alpha_k)$ at the simple root $\alpha_k$. -/
def polyPResidueDenom (N : ℕ) (mu : ℝ) (k : Fin (N + 1)) : ℝ :=
  (derivative (polyP N mu)).eval (polyPRoots N mu k)

/-- Definitional expansion of `polyPResidueDenom`. -/
theorem polyPResidueDenom_def (N : ℕ) (mu : ℝ) (k : Fin (N + 1)) :
    polyPResidueDenom N mu k = (derivative (polyP N mu)).eval (polyPRoots N mu k) := by rfl

/-- Product representation $\beta_k = 2 \prod_{s \ne k} (\alpha_k - \alpha_s)$ when $0 < \mu$. -/
theorem polyPResidueDenom_eq_two_mul_prod {N : ℕ} {mu : ℝ} (hmu : 0 < mu) (k : Fin (N + 1)) :
    polyPResidueDenom N mu k =
      2 * ∏ s ∈ Finset.univ.erase k, (polyPRoots N mu k - polyPRoots N mu s) := by
  rw [polyPResidueDenom_def, polyP_eq_two_mul_prod hmu]
  have hfac : ∏ s : Fin (N + 1), (X - C (polyPRoots N mu s)) =
      (X - C (polyPRoots N mu k)) *
        ∏ s ∈ Finset.univ.erase k, (X - C (polyPRoots N mu s)) :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)).symm
  rw [hfac, ← mul_assoc, derivative_mul, derivative_mul]
  simp [eval_prod]

/-- The residue denominator $\beta_k$ is nonzero for every $k$ when $0 < \mu$. -/
theorem polyPResidueDenom_ne_zero {N : ℕ} {mu : ℝ} (hmu : 0 < mu) (k : Fin (N + 1)) :
    polyPResidueDenom N mu k ≠ 0 := by
  rw [polyPResidueDenom_eq_two_mul_prod hmu k]
  refine mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun s hs ↦ ?_)
  exact sub_ne_zero.mpr fun h ↦ (Finset.ne_of_mem_erase hs) (polyPRoots_injective hmu h).symm

/-- Difference-quotient limit $\lim_{\eta \to \alpha_k} \frac{P(\eta)}{\eta - \alpha_k} = \beta_k$
when $0 < \mu$. -/
theorem tendsto_polyP_div_sub_eq_polyPResidueDenom {N : ℕ} {mu : ℝ} (hmu : 0 < mu)
    (k : Fin (N + 1)) :
    Tendsto (fun η ↦ (polyP N mu).eval η / (η - polyPRoots N mu k))
      (𝓝[≠] polyPRoots N mu k) (𝓝 (polyPResidueDenom N mu k)) := by
  have hd := (polyP N mu).hasDerivAt (polyPRoots N mu k)
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hroot : (polyP N mu).eval (polyPRoots N mu k) = 0 :=
    (isRoot_polyP_polyPRoots hmu k).eq_zero
  have heq : slope (fun x ↦ (polyP N mu).eval x) (polyPRoots N mu k) =
      fun η ↦ (polyP N mu).eval η / (η - polyPRoots N mu k) := by
    ext η
    rw [slope_def_field, hroot, sub_zero]
  rw [heq] at hd
  exact hd

/-- Counterexample showing that $\lim_{\eta \to \alpha_k} \frac{P(\eta)}{\eta - \alpha_k}$ does not
equal the unscaled root-difference product $\prod_{s \ne k} (\alpha_k - \alpha_s)$ (witnessed at
$N = 1, \mu = 1, k = 0$, where $P'(\alpha_0) = 6 \ne 3$). -/
theorem exists_tendsto_polyP_div_sub_ne_prod :
    ∃ (N : ℕ) (mu : ℝ) (_ : 1 ≤ N) (_ : 0 < mu) (k : Fin (N + 1)),
      polyPResidueDenom N mu k ≠
        ∏ s ∈ Finset.univ.erase k, (polyPRoots N mu k - polyPRoots N mu s) := by
  refine ⟨1, 1, le_rfl, one_pos, 0, ?_⟩
  rw [polyPResidueDenom_eq_two_mul_prod one_pos 0]
  have hne : ∏ s ∈ Finset.univ.erase (0 : Fin 2), (polyPRoots 1 1 0 - polyPRoots 1 1 s) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun s hs ↦ ?_
    exact sub_ne_zero.mpr fun h ↦
      (Finset.ne_of_mem_erase hs) (polyPRoots_injective one_pos h).symm
  intro heq
  exact hne (by linarith)

/-- Partial fraction decomposition via Lagrange interpolation at the $N + 1$ simple roots of $P$:
for $0 < \mu$ and every $\eta$ with $P(\eta) \ne 0$,
$\frac{2 Q(\eta)}{P(\eta)} = \sum_{k=0}^N \frac{2 Q(\alpha_k)}{\beta_k (\eta - \alpha_k)}$. -/
theorem two_mul_polyQ_div_polyP_eq_sum {N : ℕ} {mu : ℝ} (hmu : 0 < mu) {η : ℝ}
    (hη : (polyP N mu).eval η ≠ 0) :
    2 * (polyQ N mu).eval η / (polyP N mu).eval η =
      ∑ k : Fin (N + 1),
        (2 * (polyQ N mu).eval (polyPRoots N mu k) / polyPResidueDenom N mu k) /
          (η - polyPRoots N mu k) := by
  let L : Polynomial ℝ :=
    ∑ k : Fin (N + 1),
      C (2 * (polyQ N mu).eval (polyPRoots N mu k) / polyPResidueDenom N mu k) *
        (C 2 * ∏ s ∈ Finset.univ.erase k, (X - C (polyPRoots N mu s)))
  have hpoly_eq : C 2 * polyQ N mu = L := by
    have hdeg_diff : (C 2 * polyQ N mu - L).natDegree ≤ N := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · calc (C 2 * polyQ N mu).natDegree
            ≤ (C 2 : Polynomial ℝ).natDegree + (polyQ N mu).natDegree := natDegree_mul_le
          _ = N := by simp
      · refine (natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le N, fun k _ ↦ ?_⟩
        dsimp only [Function.comp_apply]
        have hprod_deg :
            (∏ s ∈ Finset.univ.erase k, (X - C (polyPRoots N mu s))).natDegree = N := by
          rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
          simp
        have hstep1 :
            (C (2 * (polyQ N mu).eval (polyPRoots N mu k) / polyPResidueDenom N mu k) *
              (C 2 * ∏ s ∈ Finset.univ.erase k, (X - C (polyPRoots N mu s)))).natDegree ≤
            (C (2 * (polyQ N mu).eval (polyPRoots N mu k) / polyPResidueDenom N mu k) :
              Polynomial ℝ).natDegree +
              (C 2 * ∏ s ∈ Finset.univ.erase k, (X - C (polyPRoots N mu s))).natDegree :=
          natDegree_mul_le
        have hstep2 :
            (C 2 * ∏ s ∈ Finset.univ.erase k, (X - C (polyPRoots N mu s))).natDegree ≤
              (C 2 : Polynomial ℝ).natDegree +
                (∏ s ∈ Finset.univ.erase k, (X - C (polyPRoots N mu s))).natDegree :=
          natDegree_mul_le
        simp only [natDegree_C, zero_add, hprod_deg] at hstep1 hstep2
        omega
    by_contra hne
    have hsub_ne : C 2 * polyQ N mu - L ≠ 0 := sub_ne_zero.mpr hne
    have hroots : ∀ j : Fin (N + 1), (C 2 * polyQ N mu - L).IsRoot (polyPRoots N mu j) := by
      intro j
      rw [IsRoot, eval_sub, eval_mul, eval_C]
      have hLj : L.eval (polyPRoots N mu j) = 2 * (polyQ N mu).eval (polyPRoots N mu j) := by
        dsimp only [L]
        rw [← coe_evalRingHom, map_sum, Finset.sum_eq_single j]
        · simp only [coe_evalRingHom, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
          rw [← polyPResidueDenom_eq_two_mul_prod hmu j]
          exact div_mul_cancel₀ _ (polyPResidueDenom_ne_zero hmu j)
        · intro k _ hkj
          simp only [coe_evalRingHom, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
          rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩)
            (sub_self _), mul_zero, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hLj, sub_self]
    have hcard : N + 1 ≤ (C 2 * polyQ N mu - L).roots.card := by
      have hinj := polyPRoots_injective (N := N) hmu
      have hsub_set : (Finset.univ.image (polyPRoots N mu)).val ⊆
          (C 2 * polyQ N mu - L).roots := by
        intro r hr
        rw [Finset.mem_val, Finset.mem_image] at hr
        obtain ⟨j, _, rfl⟩ := hr
        exact (mem_roots hsub_ne).mpr (hroots j)
      have hnd : (Finset.univ.image (polyPRoots N mu)).val.Nodup :=
        (Finset.univ.image (polyPRoots N mu)).nodup
      have hle_mset : (Finset.univ.image (polyPRoots N mu)).val ≤
          (C 2 * polyQ N mu - L).roots :=
        (Multiset.le_iff_subset hnd).mpr hsub_set
      have hc1 : (Finset.univ.image (polyPRoots N mu)).card = N + 1 := by
        rw [Finset.card_image_of_injective _ hinj]; simp
      have hc2 : (Finset.univ.image (polyPRoots N mu)).card ≤
          (C 2 * polyQ N mu - L).roots.card :=
        Multiset.card_le_card hle_mset
      omega
    have hcard_le : (C 2 * polyQ N mu - L).roots.card ≤ N :=
      (card_roots' _).trans hdeg_diff
    omega
  have heval := congr_arg (fun p ↦ p.eval η) hpoly_eq
  rw [eval_mul, eval_C] at heval
  rw [heval]
  dsimp only [L]
  rw [← coe_evalRingHom, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfac_eval : (polyP N mu).eval η =
      (η - polyPRoots N mu k) *
        (2 * ∏ s ∈ Finset.univ.erase k, (η - polyPRoots N mu s)) := by
    rw [polyP_eq_two_mul_prod hmu]
    have hfac : ∏ s : Fin (N + 1), (X - C (polyPRoots N mu s)) =
        (X - C (polyPRoots N mu k)) *
          ∏ s ∈ Finset.univ.erase k, (X - C (polyPRoots N mu s)) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)).symm
    rw [hfac]
    simp only [eval_mul, eval_C, eval_sub, eval_X, eval_prod]
    ring
  have hprod_ne : ∏ s ∈ Finset.univ.erase k, (η - polyPRoots N mu s) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, mul_zero] at hfac_eval
    exact hη hfac_eval
  have hsub_ne : η - polyPRoots N mu k ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hfac_eval
    exact hη hfac_eval
  simp only [coe_evalRingHom]
  rw [hfac_eval]
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  field_simp [hprod_ne, hsub_ne, polyPResidueDenom_ne_zero hmu k]

end PartialFractions

/-! ### 4. Gamma-ratio bridge and evaluation at $\alpha_0 = 0$ -/

section GammaBridge

private lemma Gamma_add_nat_eq_mul_prod (a : ℝ) (ha : 0 < a) (N : ℕ) :
    Real.Gamma (a + (N : ℝ)) = Real.Gamma a * ∏ r ∈ Finset.range N, (a + (r : ℝ)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
      Finset.prod_range_succ]
    ring

/-- Gamma-quotient evaluation of `polyQ N mu` for $0 < \mu$ and $0 \le \eta$. -/
theorem eval_polyQ_eq_gamma_ratio {N : ℕ} {mu η : ℝ} (hmu : 0 < mu) (hη : 0 ≤ η) :
    (polyQ N mu).eval η =
      (4 * mu) ^ N * Real.Gamma ((N : ℝ) + 1 / 2 + η / (4 * mu)) /
        Real.Gamma (1 / 2 + η / (4 * mu)) := by
  have ha : 0 < 1 / 2 + η / (4 * mu) := by positivity
  have hG := Gamma_add_nat_eq_mul_prod (1 / 2 + η / (4 * mu)) ha N
  have hGne : Real.Gamma (1 / 2 + η / (4 * mu)) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have harg : (N : ℝ) + 1 / 2 + η / (4 * mu) = 1 / 2 + η / (4 * mu) + (N : ℝ) := by ring
  rw [harg, hG, eval_polyQ]
  have hpow : (4 * mu) ^ N = ∏ _r ∈ Finset.range N, (4 * mu) := by simp
  have hprod : ∏ r ∈ Finset.range N, (η + 2 * mu * (2 * (r : ℝ) + 1)) =
      (4 * mu) ^ N * ∏ r ∈ Finset.range N, (1 / 2 + η / (4 * mu) + (r : ℝ)) := by
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    field_simp [hmu.ne']
    ring
  rw [hprod]
  field_simp [hGne]

/-- Gamma-quotient evaluation of `polyQEven N mu` for $0 < \mu$ and $0 \le \eta$. -/
theorem eval_polyQEven_eq_gamma_ratio {N : ℕ} {mu η : ℝ} (hmu : 0 < mu) (hη : 0 ≤ η) :
    (polyQEven N mu).eval η =
      (4 * mu) ^ N * Real.Gamma ((N : ℝ) + 1 + η / (4 * mu)) /
        Real.Gamma (1 + η / (4 * mu)) := by
  have ha : 0 < 1 + η / (4 * mu) := by positivity
  have hG := Gamma_add_nat_eq_mul_prod (1 + η / (4 * mu)) ha N
  have hGne : Real.Gamma (1 + η / (4 * mu)) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have harg : (N : ℝ) + 1 + η / (4 * mu) = 1 + η / (4 * mu) + (N : ℝ) := by ring
  rw [harg, hG, eval_polyQEven]
  have hpow : (4 * mu) ^ N = ∏ _r ∈ Finset.range N, (4 * mu) := by simp
  have hprod : ∏ r ∈ Finset.range N, (η + 2 * mu * (2 * (r : ℝ) + 2)) =
      (4 * mu) ^ N * ∏ r ∈ Finset.range N, (1 + η / (4 * mu) + (r : ℝ)) := by
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    field_simp [hmu.ne']
    ring
  rw [hprod]
  field_simp [hGne]

/-- Gamma-ratio identity for $\frac{2 Q(\eta)}{P(\eta)}$ for all $0 < \mu$ and $0 < \eta$. -/
theorem two_mul_polyQ_div_polyP_eq_gamma {N : ℕ} {mu η : ℝ} (hmu : 0 < mu) (hη : 0 < η) :
    (2 / η) *
        (Real.Gamma (1 + η / (4 * mu)) * Real.Gamma ((N : ℝ) + 1 / 2 + η / (4 * mu))) /
        (Real.Gamma (1 + η / (4 * mu)) * Real.Gamma ((N : ℝ) + 1 / 2 + η / (4 * mu)) +
          Real.Gamma ((N : ℝ) + 1 + η / (4 * mu)) * Real.Gamma (1 / 2 + η / (4 * mu))) =
      2 * (polyQ N mu).eval η / (polyP N mu).eval η := by
  have hQ := eval_polyQ_eq_gamma_ratio (N := N) hmu hη.le
  have hQE := eval_polyQEven_eq_gamma_ratio (N := N) hmu hη.le
  have hP : (polyP N mu).eval η = η * ((polyQ N mu).eval η + (polyQEven N mu).eval η) := by
    simp [polyP, polyH]
  rw [hP, hQ, hQE]
  have hG1 : 0 < Real.Gamma (1 / 2 + η / (4 * mu)) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma (1 + η / (4 * mu)) := Real.Gamma_pos_of_pos (by positivity)
  have hG3 : 0 < Real.Gamma ((N : ℝ) + 1 / 2 + η / (4 * mu)) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hG4 : 0 < Real.Gamma ((N : ℝ) + 1 + η / (4 * mu)) :=
    Real.Gamma_pos_of_pos (by positivity)
  have h4mu : (4 * mu) ^ N ≠ 0 := by positivity
  have hden : Real.Gamma (1 + η / (4 * mu)) * Real.Gamma ((N : ℝ) + 1 / 2 + η / (4 * mu)) +
      Real.Gamma ((N : ℝ) + 1 + η / (4 * mu)) * Real.Gamma (1 / 2 + η / (4 * mu)) ≠ 0 := by
    positivity
  field_simp [hη.ne', hG1.ne', hG2.ne', h4mu, hden]

/-- Evaluation of the zero-mode residue
$\frac{2 Q(0)}{\beta_0} = \frac{2 \binom{2N}{N}}{\binom{2N}{N} + 4^N}$ for $0 < \mu$. -/
theorem two_mul_polyQ_zero_div_polyPResidueDenom_zero {N : ℕ} {mu : ℝ} (hmu : 0 < mu) :
    2 * (polyQ N mu).eval 0 / polyPResidueDenom N mu 0 =
      2 * ((Nat.choose (2 * N) N : ℝ)) / ((Nat.choose (2 * N) N : ℝ) + (4 : ℝ) ^ N) := by
  have hderiv : polyPResidueDenom N mu 0 = (polyH N mu).eval 0 := by
    rw [polyPResidueDenom_def, polyPRoots_zero hmu, polyP, derivative_mul, derivative_X, one_mul,
      eval_add, eval_mul, eval_X, zero_mul, add_zero]
  rw [hderiv, eval_polyH]
  have hQ0 := eval_polyQ_eq_gamma_ratio (N := N) hmu le_rfl
  have hQE0 := eval_polyQEven_eq_gamma_ratio (N := N) hmu le_rfl
  simp only [zero_div, add_zero] at hQ0 hQE0
  rw [Real.Gamma_nat_add_half_eq_factorial, Real.Gamma_one_half_eq] at hQ0
  rw [Real.Gamma_nat_eq_factorial, Real.Gamma_one, div_one] at hQE0
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h4mu : (4 * mu) ^ N ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ N ≠ 0 := by positivity
  have hfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hchoose : ((2 * N).factorial : ℝ) =
      (Nat.choose (2 * N) N : ℝ) * (N.factorial : ℝ) * (N.factorial : ℝ) := by
    have hnat : (2 * N).factorial = Nat.choose (2 * N) N * N.factorial * N.factorial := by
      have hc := Nat.choose_mul_factorial_mul_factorial (show N ≤ 2 * N by omega)
      have hsub : 2 * N - N = N := by omega
      rw [hsub] at hc
      exact hc.symm
    exact_mod_cast hnat
  have hQ0' : (polyQ N mu).eval 0 =
      (4 * mu) ^ N * (Nat.choose (2 * N) N : ℝ) * (N.factorial : ℝ) / (4 : ℝ) ^ N := by
    rw [hQ0, hchoose]
    field_simp [hsqrt, h4, hfac]
  have hQE0' : (polyQEven N mu).eval 0 = (4 * mu) ^ N * (N.factorial : ℝ) := by
    rw [hQE0]
  rw [hQ0', hQE0']
  have hden1 : (Nat.choose (2 * N) N : ℝ) + (4 : ℝ) ^ N ≠ 0 := by positivity
  field_simp [h4mu, h4, hfac, hden1]

/-- Equivalence between the binomial and Gamma representations of $\rho(0)$:
$\frac{2 \binom{2N}{N}}{\binom{2N}{N} + 4^N} =
  \frac{2}{1 + \frac{\sqrt{\pi} N!}{\Gamma(N + 1/2)}}$. -/
theorem two_mul_choose_div_eq_gamma (N : ℕ) :
    2 * ((Nat.choose (2 * N) N : ℝ)) / ((Nat.choose (2 * N) N : ℝ) + (4 : ℝ) ^ N) =
      2 / (1 + Real.sqrt Real.pi * (N.factorial : ℝ) / Real.Gamma ((N : ℝ) + 1 / 2)) := by
  rw [Real.Gamma_nat_add_half_eq_factorial]
  have hchoose : ((2 * N).factorial : ℝ) =
      (Nat.choose (2 * N) N : ℝ) * (N.factorial : ℝ) * (N.factorial : ℝ) := by
    have hnat : (2 * N).factorial = Nat.choose (2 * N) N * N.factorial * N.factorial := by
      have hc := Nat.choose_mul_factorial_mul_factorial (show N ≤ 2 * N by omega)
      have hsub : 2 * N - N = N := by omega
      rw [hsub] at hc
      exact hc.symm
    exact_mod_cast hnat
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h4 : (4 : ℝ) ^ N ≠ 0 := by positivity
  have hfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hcpos : (0 : ℝ) < (Nat.choose (2 * N) N : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [hchoose]
  have hden1 : (Nat.choose (2 * N) N : ℝ) + (4 : ℝ) ^ N ≠ 0 := by positivity
  field_simp [hsqrt, h4, hfac, hcpos.ne', hden1]

end GammaBridge

end Papers.arxiv_2201_03977
