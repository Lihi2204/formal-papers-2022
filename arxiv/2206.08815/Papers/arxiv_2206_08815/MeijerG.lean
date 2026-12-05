module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MellinTransform.Convolution
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2206_08815.MeijerG.Contiguous
public import Papers.arxiv_2206_08815.MeijerG.SmallZ

import PaperLib.Analysis.MellinTransform.Inversion
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Product-Ensemble Meijer $G$-Kernels, Polynomial Contiguous Case, and Origin Asymptotics

This module specializes the Meijer $G$-function framework (`MeijerG.Core`, `MeijerG.LoopSummable`,
`MeijerG.Contiguous`, `MeijerG.SmallZ`) to the product-of-Ginibre-matrices ensemble kernels
$G^{m,0}_{0,m}(-; \mathbf{0} \mid x)$, $G^{m,1}_{1,m+1}(1; \mathbf{j}, 0 \mid x)$, and
$G^{m+1,0}_{1,m+1}(1; 0, \mathbf{j} \mid x)$ under standard Lean axioms, proving:
1. the polynomial specialization of the contiguous Meijer $G$ identity on `IsMeijerGDomain` when
   $a_n \ge b_m \ge 0$ are nonnegative integers (`meijerGContiguousPoly`,
   `meijerG_sub_contiguous_eq_eval_polynomial`);
2. real-valuedness, strict positivity, continuity, and Mellin-convolution reduction of
   `productMeijerWeight`;
3. full, lower-truncated, and upper-tail Mellin moments
   (`integral_Ioi_rpow_mul_productMeijerWeight`, `integral_Ioo_pow_mul_productMeijerWeight`,
   `integral_Ioi_pow_sub_one_mul_productMeijerWeight_eq_productMeijerUpper`), nonnegativity and
   the complement sum $((j - 1)!)^m$ (`productMeijerLower_add_productMeijerUpper`), and $m = 1$
   specializations to $\exp(-x)$ and the regularized incomplete Gamma functions $P(j, x)$ and
   $Q(j, x)$;
4. uniform vertical-line power bounds (`productMeijerLower_le_const_mul_rpow`) and real
   $x \to 0^+$ specializations (`productMeijerLower_sub_leading_isBigO_one`,
   `productMeijerLower_sub_leading_isBigO_ge_two`) derived from `MeijerG.SmallZ`.

## Main declarations

* `Papers.arxiv_2206_08815.meijerGContiguousPoly`,
  `Papers.arxiv_2206_08815.meijerG_sub_contiguous_eq_eval_polynomial`: explicit polynomial
  evaluation of the contiguous Meijer $G$ combination when $b_m, a_n \in \mathbb{N}$ with
  $b_m \le a_n$ on `IsMeijerGDomain`.
* `Papers.arxiv_2206_08815.productMeijerWeight`,
  `Papers.arxiv_2206_08815.productMeijerLower`,
  `Papers.arxiv_2206_08815.productMeijerUpper`: real product-ensemble Meijer $G$-kernels
  $G^{m,0}_{0,m}(-; \mathbf{0} \mid x)$, $G^{m,1}_{1,m+1}(1; \mathbf{j}, 0 \mid x)$, and
  $G^{m+1,0}_{1,m+1}(1; 0, \mathbf{j} \mid x)$.
* `Papers.arxiv_2206_08815.productMeijerWeight_one`,
  `Papers.arxiv_2206_08815.productMeijerWeight_one_sq`,
  `Papers.arxiv_2206_08815.productMeijerLower_one_eq_regularizedGamma`,
  `Papers.arxiv_2206_08815.productMeijerUpper_one_eq_regularizedUpperGamma`: $m = 1$
  specializations.
* `integral_Ioi_rpow_mul_productMeijerWeight`, `integral_Ioi_pow_mul_productMeijerWeight`,
  `integral_Ioo_pow_sub_one_mul_productMeijerWeight`, `integral_Ioo_pow_mul_productMeijerWeight`,
  `integral_Ioi_pow_sub_one_mul_productMeijerWeight_eq_productMeijerUpper`,
  `productMeijerLower_add_productMeijerUpper`: moment integrals and complement identity.
* `Papers.arxiv_2206_08815.productMeijerLower_le_const_mul_rpow`,
  `Papers.arxiv_2206_08815.productMeijerLower_sub_leading_isBigO_one`,
  `Papers.arxiv_2206_08815.productMeijerLower_sub_leading_isBigO_ge_two`: uniform power bound and
  real small-$x$ asymptotics ($m = 1$ and $m \ge 2$). Re-exports `productLowerParams`,
  `productLowerParams_def`, `meijerGIntegrand_productLower_eq`, and
  `residue_meijerGIntegrand_zero_one_one_one` via `MeijerG.SmallZ`.

## Source correspondence

In `ABEv2.tex` (`arXiv:2206.08815v2`):
* Eq. `\eqref{MeijG 1001}`: `productMeijerWeight_one`, `productMeijerWeight_one_sq`.
* Eq. `\eqref{Meijer G PQ}`: `productMeijerLower_one_eq_regularizedGamma`,
  `productMeijerUpper_one_eq_regularizedUpperGamma`.
* Eq. `\eqref{Norm products}`: `integral_Ioi_rpow_mul_productMeijerWeight`,
  `integral_Ioi_pow_mul_productMeijerWeight`.
* Eq. `\eqref{hj1Prod}`, `\eqref{hj2Prod}`: `integral_Ioo_pow_mul_productMeijerWeight`,
  `integral_Ioi_pow_sub_one_mul_productMeijerWeight_eq_productMeijerUpper`.
* Eq. `\eqref{Meijer G sum j!}`: `productMeijerLower_add_productMeijerUpper`.
* Remark 3 after Proposition A.1:
  `meijerGContiguousPoly`, `meijerG_sub_contiguous_eq_eval_polynomial`.
* Proposition A.2:
  `productMeijerLower_sub_leading_isBigO_one`, `productMeijerLower_sub_leading_isBigO_ge_two`,
  `productMeijerLower_le_const_mul_rpow`.

## Formalization Notes

None. (In Proposition A.2, `arXiv:2206.08815v2`, the standing product-ensemble parameter is
$m \ge 1$ and the two printed asymptotic remainder cases cover $m = 1$ and $m \ge 2$; at $m = 0$,
the Mellin--Barnes integrand $z^s \Gamma(s) / \Gamma(1 + s) = z^s / s$ has its sole pole at
$s = 0$ with residue $1$ and zero residues on $\mathrm{Re}(s) > 0$, as recorded in
`residue_meijerGIntegrand_zero_one_one_one` in `MeijerG.SmallZ`.)
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Asymptotics Interval Real ComplexConjugate

namespace Papers.arxiv_2206_08815

/-! ### Polynomial contiguous specialization when $a_n \ge b_m \ge 0$ are integers -/

/-- Explicit complex polynomial representing the finite series of the contiguous Meijer $G$
identity when $b_m = d_0 \in \mathbb{N}$ and $a_n = d_0 + k$ ($k \in \mathbb{N}$). -/
def meijerGContiguousPoly (m n p q : ℕ) (a : Fin (p + 1) → ℂ) (b : Fin (q + 1) → ℂ)
    (d₀ k : ℕ) : Polynomial ℂ :=
  ∑ ν ∈ Finset.range k, Polynomial.monomial (d₀ + ν) (meijerGContiguousTerm m n p q a b k 1 ν)

/-- Unfolding lemma for `meijerGContiguousPoly`. -/
theorem meijerGContiguousPoly_def (m n p q : ℕ) (a : Fin (p + 1) → ℂ) (b : Fin (q + 1) → ℂ)
    (d₀ k : ℕ) :
    meijerGContiguousPoly m n p q a b d₀ k =
      ∑ ν ∈ Finset.range k,
        Polynomial.monomial (d₀ + ν) (meijerGContiguousTerm m n p q a b k 1 ν) := by
  rfl

/-- Degree bound $\deg P < d_0 + k$ for `meijerGContiguousPoly` whenever $1 \le k$. -/
theorem meijerGContiguousPoly_natDegree_lt (m n p q : ℕ) (a : Fin (p + 1) → ℂ)
    (b : Fin (q + 1) → ℂ) (d₀ : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (meijerGContiguousPoly m n p q a b d₀ k).natDegree < d₀ + k := by
  rw [meijerGContiguousPoly_def]
  have hle : (∑ ν ∈ Finset.range k,
        Polynomial.monomial (d₀ + ν) (meijerGContiguousTerm m n p q a b k 1 ν)).natDegree ≤
      d₀ + (k - 1) := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun ν hν ↦ ?_
    have hν_lt : ν < k := Finset.mem_range.mp hν
    exact (Polynomial.natDegree_monomial_le _).trans (by omega)
  omega

private lemma eval_sum_monomial_range (z : ℂ) (f : ℕ → ℂ) (d₀ : ℕ) :
    ∀ k : ℕ, (∑ ν ∈ Finset.range k, Polynomial.monomial (d₀ + ν) (f ν)).eval z =
      ∑ ν ∈ Finset.range k, f ν * z ^ (d₀ + ν)
  | 0 => by simp
  | k + 1 => by
      rw [Finset.sum_range_succ, Polynomial.eval_add, eval_sum_monomial_range z f d₀ k,
        Polynomial.eval_monomial, Finset.sum_range_succ]

/-- When $b_m = d_0 \in \mathbb{N}$ and $a_n = d_0 + k$ ($k \in \mathbb{N}$), the contiguous
Meijer $G$ linear combination evaluates on the full convergence domain `IsMeijerGDomain` to the
polynomial `meijerGContiguousPoly`. -/
theorem meijerG_sub_contiguous_eq_eval_polynomial {m n p q : ℕ} (hnp : n ≤ p) (hmq : m ≤ q)
    (a : Fin (p + 1) → ℂ) (b : Fin (q + 1) → ℂ) {d₀ k : ℕ}
    (hb : b ⟨m, Nat.lt_succ_of_le hmq⟩ = (d₀ : ℂ))
    (ha : a ⟨n, Nat.lt_succ_of_le hnp⟩ = ((d₀ + k : ℕ) : ℂ))
    (hsep_bm : ∀ (l : Fin n) (r : ℕ),
      a ⟨l.1, by omega⟩ - b ⟨m, Nat.lt_succ_of_le hmq⟩ ≠ ((r + 1 : ℕ) : ℂ))
    (hsep_an : ∀ (j : Fin m) (r : ℕ),
      a ⟨n, Nat.lt_succ_of_le hnp⟩ - b ⟨j.1, by omega⟩ ≠ ((r + 1 : ℕ) : ℂ))
    {z : ℂ} (hdom : IsMeijerGDomain m (n + 1) (p + 1) (q + 1) z) :
    meijerG m (n + 1) (p + 1) (q + 1) a b z -
        (-1 : ℂ) ^ k * meijerG (m + 1) n (p + 1) (q + 1) a b z =
      (meijerGContiguousPoly m n p q a b d₀ k).eval z := by
  have hab : a ⟨n, Nat.lt_succ_of_le hnp⟩ - b ⟨m, Nat.lt_succ_of_le hmq⟩ = (k : ℂ) := by
    rw [ha, hb]; push_cast; ring
  rw [meijerG_sub_contiguous hnp hmq a b hab hsep_bm hsep_an hdom,
    meijerGContiguousPoly_def, eval_sum_monomial_range]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [meijerGContiguousTerm_of_le hnp hmq, meijerGContiguousTerm_of_le hnp hmq]
  dsimp only
  have hc_eq : b ⟨m, Nat.lt_succ_of_le hmq⟩ + (ν : ℂ) = ((d₀ + ν : ℕ) : ℂ) := by
    rw [hb]; push_cast; rfl
  rw [Complex.one_cpow, mul_one, hc_eq, Complex.cpow_natCast]

/-! ### Section 3: Product-ensemble Meijer $G$-kernels, positivity, moments, and $m = 1$ cases -/


/-- Parameter vector for $G^{m+1,0}_{1,m+1}(1; 0, \mathbf{j} \mid x)$ with $0$ first followed
by $j$ repeated $m$ times. -/
def productUpperParams (m j : ℕ) : Fin (m + 1) → ℂ :=
  fun i ↦ if i.1 = 0 then 0 else (j : ℂ)

/-- Unfolding lemma for `productUpperParams`. -/
theorem productUpperParams_def (m j : ℕ) (i : Fin (m + 1)) :
    productUpperParams m j i = if i.1 = 0 then 0 else (j : ℂ) := by rfl

/-- Real product-Ginibre weight $G^{m,0}_{0,m}(-; \mathbf{0} \mid x)$ on $\mathbb{R}$. -/
def productMeijerWeight (m : ℕ) (x : ℝ) : ℝ :=
  (meijerG m 0 0 m (fun i ↦ i.elim0) (fun _ ↦ 0) (x : ℂ)).re

/-- Real incomplete product-Ginibre Meijer $G$-function
$G^{m,1}_{1,m+1}(1; \mathbf{j}, 0 \mid x)$ on $\mathbb{R}$. -/
def productMeijerLower (m j : ℕ) (x : ℝ) : ℝ :=
  (meijerG m 1 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j) (x : ℂ)).re

/-- Real complementary incomplete product-Ginibre Meijer $G$-function
$G^{m+1,0}_{1,m+1}(1; 0, \mathbf{j} \mid x)$ on $\mathbb{R}$. -/
def productMeijerUpper (m j : ℕ) (x : ℝ) : ℝ :=
  (meijerG (m + 1) 0 1 (m + 1) (fun _ ↦ 1) (productUpperParams m j) (x : ℂ)).re

/-- Unfolding lemma for `productMeijerWeight`. -/
theorem productMeijerWeight_def (m : ℕ) (x : ℝ) :
    productMeijerWeight m x =
      (meijerG m 0 0 m (fun i ↦ i.elim0) (fun _ ↦ 0) (x : ℂ)).re := by rfl

/-- Unfolding lemma for `productMeijerLower`. -/
theorem productMeijerLower_def (m j : ℕ) (x : ℝ) :
    productMeijerLower m j x =
      (meijerG m 1 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j) (x : ℂ)).re := by rfl

/-- Unfolding lemma for `productMeijerUpper`. -/
theorem productMeijerUpper_def (m j : ℕ) (x : ℝ) :
    productMeijerUpper m j x =
      (meijerG (m + 1) 0 1 (m + 1) (fun _ ↦ 1) (productUpperParams m j) (x : ℂ)).re := by rfl

private lemma meijerG_productLower_sector {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    |(x : ℂ).arg| <
      ((((m : ℝ) + ((1 : ℕ) : ℝ)) - (((1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ)) / 2) * Real.pi) := by
  rw [Complex.arg_ofReal_of_nonneg hx, abs_zero]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  exact mul_pos (by push_cast; linarith) Real.pi_pos

/-- Complex iterated multiplicative Mellin convolution of $t \mapsto e^{-t}$ with $m$ factors
($m \ge 1$). -/
def expMellinIterC : ℕ → ℝ → ℂ
  | 0 => fun _ ↦ 0
  | 1 => fun x ↦ (Real.exp (-x) : ℂ)
  | m + 2 => fun x ↦
      MeasureTheory.mellinMulConv (expMellinIterC (m + 1)) (fun t ↦ (Real.exp (-t) : ℂ)) x

/-- Real iterated multiplicative Mellin convolution of $t \mapsto e^{-t}$ with $m$ factors
($m \ge 1$). -/
def expMellinIter (m : ℕ) (x : ℝ) : ℝ :=
  (expMellinIterC m x).re

@[simp]
lemma expMellinIterC_one (x : ℝ) : expMellinIterC 1 x = (Real.exp (-x) : ℂ) := by rfl

lemma expMellinIterC_succ_succ (m : ℕ) (x : ℝ) :
    expMellinIterC (m + 2) x =
      MeasureTheory.mellinMulConv (expMellinIterC (m + 1)) (fun t ↦ (Real.exp (-t) : ℂ)) x := by
  rfl

@[simp]
lemma expMellinIter_one (x : ℝ) : expMellinIter 1 x = Real.exp (-x) := by
  rw [expMellinIter, expMellinIterC_one, Complex.ofReal_re]

private lemma expMellinIterC_ofReal_nonneg (m : ℕ) :
    ∀ x : ℝ, (expMellinIterC m x).im = 0 ∧ 0 ≤ (expMellinIterC m x).re := by
  induction m with
  | zero =>
    intro x
    change ((0 : ℂ)).im = 0 ∧ 0 ≤ ((0 : ℂ)).re
    simp
  | succ m ih =>
    cases m with
    | zero =>
      intro x
      rw [expMellinIterC_one]
      exact ⟨Complex.ofReal_im _, (Real.exp_pos _).le⟩
    | succ m =>
      intro x
      rw [expMellinIterC_succ_succ, MeasureTheory.mellinMulConv_eq_integral]
      have hreal : ∀ t : ℝ,
          (t⁻¹ • (expMellinIterC (m + 1) (x / t) * (Real.exp (-t) : ℂ))).im = 0 := fun t ↦ by
        have him := (ih (x / t)).1
        simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          him, mul_zero, zero_mul, add_zero]
      constructor
      · by_cases hint : IntegrableOn (fun t : ℝ ↦ t⁻¹ • (expMellinIterC (m + 1) (x / t) *
            (Real.exp (-t) : ℂ))) (Ioi 0)
        · rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
          exact setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ hreal t
        · rw [integral_undef hint]; simp
      · by_cases hint : IntegrableOn (fun t : ℝ ↦ t⁻¹ • (expMellinIterC (m + 1) (x / t) *
            (Real.exp (-t) : ℂ))) (Ioi 0)
        · rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
          refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
          have hre_pos : 0 ≤ (expMellinIterC (m + 1) (x / t)).re := (ih (x / t)).2
          simp only [Complex.reCLM_apply, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
          exact mul_nonneg (inv_nonneg.mpr ht.le) (mul_nonneg hre_pos (Real.exp_pos _).le)
        · rw [integral_undef hint]; simp

private lemma expMellinIterC_eq_ofReal (m : ℕ) (x : ℝ) :
    expMellinIterC m x = (expMellinIter m x : ℂ) :=
  Complex.ext rfl (expMellinIterC_ofReal_nonneg m x).1

private lemma expMellinIter_nonneg (m : ℕ) (x : ℝ) : 0 ≤ expMellinIter m x :=
  (expMellinIterC_ofReal_nonneg m x).2

private lemma mellinConvergent_ofReal_exp_neg {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun x : ℝ ↦ (Real.exp (-x) : ℂ)) s :=
  (Complex.GammaIntegral_convergent hs).congr_fun
    (fun _ _ ↦ by simp [smul_eq_mul, Complex.ofReal_exp, mul_comm]) measurableSet_Ioi

private lemma mellin_ofReal_exp_neg {s : ℂ} (hs : 0 < s.re) :
    mellin (fun x : ℝ ↦ (Real.exp (-x) : ℂ)) s = Complex.Gamma s := by
  have hg := Complex.Gamma_eq_integral hs
  rw [Complex.GammaIntegral] at hg
  rw [mellin, hg]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    simp [smul_eq_mul, Complex.ofReal_exp, mul_comm]

private lemma hasMellin_expMellinIterC (m : ℕ) (hm : 1 ≤ m) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (expMellinIterC m) s ((Complex.Gamma s) ^ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero =>
    change HasMellin (fun x : ℝ ↦ (Real.exp (-x) : ℂ)) s ((Complex.Gamma s) ^ 1)
    rw [pow_one]
    exact ⟨mellinConvergent_ofReal_exp_neg hs, mellin_ofReal_exp_neg hs⟩
  | succ k ih =>
    obtain ⟨hmc, hmell⟩ := ih (Nat.succ_le_succ (Nat.zero_le k))
    have h1 := MeasureTheory.hasMellin_mellinMulConv hmc (mellinConvergent_ofReal_exp_neg hs)
    rwa [hmell, mellin_ofReal_exp_neg hs, ← pow_succ] at h1

private lemma meijerG_productWeight_eq_mellinInv (m : ℕ) (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x)
    {σ : ℝ} (hσ : 0 < σ) :
    meijerG m 0 0 m (fun i ↦ i.elim0) (fun _ ↦ 0) (x : ℂ) =
      mellinInv σ (fun s ↦ (Complex.Gamma s) ^ m) x := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hsec_idx : 0 + m < 2 * (m + 0) := by omega
  have hsec : |(x : ℂ).arg| <
      ((((m : ℝ) + ((0 : ℕ) : ℝ)) - (((0 : ℕ) : ℝ) + (m : ℝ)) / 2) * Real.pi) := by
    rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    exact mul_pos (by push_cast; linarith) Real.pi_pos
  have hσa : ∀ k : Fin 0, ((fun i : Fin 0 ↦ (i.elim0 : ℂ))
      ⟨k.1, lt_of_lt_of_le k.2 (Nat.zero_le 0)⟩ - 1).re < -σ := fun k ↦ k.elim0
  have hσb : ∀ j : Fin m,
      -σ < ((fun _ : Fin m ↦ (0 : ℂ)) ⟨j.1, lt_of_lt_of_le j.2 le_rfl⟩).re := fun _ ↦ by simp [hσ]
  rw [meijerG_eq_verticalIntegral (Nat.zero_le 0) le_rfl hsec_idx _ _ hx0 hsec hσa hσb]
  have hflip := integral_neg_eq_self (fun t : ℝ ↦
    meijerGIntegrand m 0 0 m (fun i ↦ i.elim0) (fun _ ↦ 0) (x : ℂ)
      (((-σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) volume
  rw [← hflip, mellinInv, one_div, Complex.real_smul, Complex.ofReal_inv]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  have hpt : ((-σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I =
      -((σ : ℂ) + (t : ℂ) * Complex.I) := by push_cast; ring
  rw [meijerGIntegrand_apply, meijerGKernel_of_le (Nat.zero_le 0) le_rfl, hpt]
  have hp1 : (∏ j : Fin m,
      Complex.Gamma ((fun _ : Fin m ↦ (0 : ℂ)) ⟨j.1, lt_of_lt_of_le j.2 le_rfl⟩ -
        -((σ : ℂ) + (t : ℂ) * Complex.I))) =
      (Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)) ^ m := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp
  have hp2 : (∏ j : Fin 0,
      Complex.Gamma (1 - (fun i : Fin 0 ↦ (i.elim0 : ℂ))
        ⟨j.1, lt_of_lt_of_le j.2 (Nat.zero_le 0)⟩ +
        -((σ : ℂ) + (t : ℂ) * Complex.I))) = 1 := Fin.prod_univ_zero _
  have hp3 : (∏ j : Fin (m - m),
      (Complex.Gamma (1 - (fun _ : Fin m ↦ (0 : ℂ)) ⟨m + j.1, by omega⟩ +
        -((σ : ℂ) + (t : ℂ) * Complex.I)))⁻¹) = 1 := by simp
  have hp4 : (∏ j : Fin (0 - 0),
      (Complex.Gamma ((fun i : Fin 0 ↦ (i.elim0 : ℂ)) ⟨0 + j.1, by omega⟩ -
        -((σ : ℂ) + (t : ℂ) * Complex.I)))⁻¹) = 1 := by simp
  rw [hp1, hp2, hp3, hp4, mul_one, mul_one, mul_one, smul_eq_mul]

private lemma verticalIntegrable_Gamma_pow (m : ℕ) (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) :
    Complex.VerticalIntegrable (fun s : ℂ ↦ (Complex.Gamma s) ^ m) σ := by
  have hsec1 : |(1 : ℂ).arg| <
      ((((m : ℝ) + ((0 : ℕ) : ℝ)) - (((0 : ℕ) : ℝ) + (m : ℝ)) / 2) * Real.pi) := by
    rw [Complex.arg_one, abs_zero]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    exact mul_pos (by push_cast; linarith) Real.pi_pos
  have hint := integrable_meijerGIntegrand_vertical (m := m) (n := 0) (p := 0) (q := m)
    (Nat.zero_le 0) le_rfl (fun i ↦ i.elim0) (fun _ ↦ 0) (z := (1 : ℂ)) one_ne_zero
    hsec1 (σ := -σ) (fun k ↦ k.elim0) (fun _ r heq ↦ by
      simp at heq; linarith [Nat.cast_nonneg (α := ℝ) r])
  rw [Complex.VerticalIntegrable]
  refine hint.comp_neg.congr (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  have hpt : ((-σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I =
      -((σ : ℂ) + (t : ℂ) * Complex.I) := by push_cast; ring
  rw [meijerGIntegrand_apply, meijerGKernel_of_le (Nat.zero_le 0) le_rfl, hpt]
  simp

private lemma eq_mellinInv_of_continuousOn_expMellinIterC {m : ℕ} (hm : 1 ≤ m)
    (hcont : ContinuousOn (expMellinIterC m) (Ioi 0)) {x : ℝ} (hx : 0 < x) {σ : ℝ} (hσ : 0 < σ) :
    expMellinIterC m x = mellinInv σ (fun s ↦ (Complex.Gamma s) ^ m) x := by
  have hmell := hasMellin_expMellinIterC m hm (s := (σ : ℂ)) (by simpa using hσ)
  have hFf := verticalIntegrable_Gamma_pow m hm hσ
  have hline : mellinInv σ (fun s ↦ (Complex.Gamma s) ^ m) x =
      mellinInv σ (mellin (expMellinIterC m)) x := by
    rw [mellinInv, mellinInv]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
    have hmt := (hasMellin_expMellinIterC m hm (s := (σ : ℂ) + (t : ℂ) * Complex.I)
      (by rw [hre]; exact hσ)).2
    change (x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) •
        (Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)) ^ m =
      (x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) •
        mellin (expMellinIterC m) ((σ : ℂ) + (t : ℂ) * Complex.I)
    rw [hmt]
  rw [hline]
  exact (mellinInv_mellin_eq σ (expMellinIterC m) hx hmell.1
    (hFf.congr (Eventually.of_forall fun t ↦ by
      have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
      exact ((hasMellin_expMellinIterC m hm (s := (σ : ℂ) + (t : ℂ) * Complex.I)
        (by rw [hre]; exact hσ)).2).symm))
    (hcont.continuousAt (isOpen_Ioi.mem_nhds hx))).symm

private lemma expMellinIterC_continuousOn (m : ℕ) (hm : 1 ≤ m) :
    ContinuousOn (expMellinIterC m) (Ioi 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero =>
    exact fun x _ ↦ (Continuous.continuousAt (by fun_prop : Continuous fun x : ℝ ↦
      (Real.exp (-x) : ℂ))).continuousWithinAt
  | succ k ih =>
    have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have ih_cont := ih hk
    let C₀ : ℝ := (2 * Real.pi)⁻¹ *
      ∫ t : ℝ, ‖(Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I)) ^ (k + 1)‖
    have hC₀_nonneg : 0 ≤ C₀ := by positivity
    have hbd_prev : ∀ {y : ℝ}, 0 < y → ‖expMellinIterC (k + 1) y‖ ≤ C₀ * y⁻¹ := fun {y} hy ↦ by
      rw [eq_mellinInv_of_continuousOn_expMellinIterC hk ih_cont hy zero_lt_one]
      have hle := MeasureTheory.norm_mellinInv_le 1 (fun s : ℂ ↦ (Complex.Gamma s) ^ (k + 1)) hy
      rw [Real.rpow_neg_one] at hle
      exact hle.trans_eq (by dsimp [C₀]; ring)
    intro x hx
    have hx0 : 0 < x := hx
    have hlo : 0 < x / 2 := half_pos hx0
    let K : ℝ := C₀ * (x / 2)⁻¹
    have hball : Ioo (x / 2) (3 * x / 2) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
    have hcont_at : ContinuousAt (fun y : ℝ ↦
        ∫ t : ℝ in Ioi 0, t⁻¹ • (expMellinIterC (k + 1) (y / t) * (Real.exp (-t) : ℂ))) x := by
      refine MeasureTheory.continuousAt_of_dominated
        (bound := fun t : ℝ ↦ K * Real.exp (-t)) ?_ ?_ ?_ ?_
      · filter_upwards [hball] with y hy
        have hy0 : 0 < y := hlo.trans hy.1
        have hcont_t : ContinuousOn (fun t : ℝ ↦
            t⁻¹ • (expMellinIterC (k + 1) (y / t) * (Real.exp (-t) : ℂ))) (Ioi 0) := fun t ht ↦ by
          have ht0 : 0 < t := ht
          have hdiv_cont : ContinuousAt (fun u : ℝ ↦ expMellinIterC (k + 1) (y / u)) t :=
            (ih_cont.continuousAt (isOpen_Ioi.mem_nhds (div_pos hy0 ht0))).comp
              (continuousAt_const.div continuousAt_id ht0.ne')
          exact ((continuousAt_id.inv₀ ht0.ne').smul
            (hdiv_cont.mul (by fun_prop : Continuous fun u : ℝ ↦
              (Real.exp (-u) : ℂ)).continuousAt)).continuousWithinAt
        exact hcont_t.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [hball] with y hy
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        have hy0 : 0 < y := hlo.trans hy.1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le), norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        calc t⁻¹ * (‖expMellinIterC (k + 1) (y / t)‖ * Real.exp (-t))
            ≤ t⁻¹ * ((C₀ * (y / t)⁻¹) * Real.exp (-t)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hbd_prev (div_pos hy0 ht0)) (Real.exp_pos _).le)
                (inv_nonneg.mpr ht0.le)
          _ = C₀ * y⁻¹ * Real.exp (-t) := by field_simp [ht0.ne', hy0.ne']
          _ ≤ K * Real.exp (-t) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (inv_anti₀ hlo hy.1.le) hC₀_nonneg)
                (Real.exp_pos _).le
      · refine ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul K).congr
          (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        simp
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        have hlin : ContinuousAt (fun y : ℝ ↦ y / t) x :=
          (continuous_id.div_const t).continuousAt
        have hdiv_cont : ContinuousAt (fun y : ℝ ↦ expMellinIterC (k + 1) (y / t)) x :=
          ContinuousAt.comp (g := expMellinIterC (k + 1)) (f := fun y : ℝ ↦ y / t)
            (ih_cont.continuousAt (isOpen_Ioi.mem_nhds (div_pos hx0 ht0))) hlin
        exact (hdiv_cont.mul continuousAt_const).const_smul t⁻¹
    exact (hcont_at.congr (Eventually.of_forall fun y ↦ by
      rw [expMellinIterC_succ_succ, MeasureTheory.mellinMulConv_eq_integral])).continuousWithinAt

/-- On $(0, \infty)$ ($m \ge 1$), $G^{m,0}_{0,m}(-; \mathbf{0} \mid x)$ equals the $m$-fold
multiplicative Mellin convolution of $t \mapsto e^{-t}$. -/
theorem meijerG_productWeight_eq_expMellinIterC (m : ℕ) (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    meijerG m 0 0 m (fun i ↦ i.elim0) (fun _ ↦ 0) (x : ℂ) = expMellinIterC m x := by
  rw [meijerG_productWeight_eq_mellinInv m hm hx zero_lt_one,
    eq_mellinInv_of_continuousOn_expMellinIterC hm (expMellinIterC_continuousOn m hm) hx
      zero_lt_one]

/-- Vanishing of the imaginary part of $G^{m,0}_{0,m}(-; \mathbf{0} \mid x)$ for $m \ge 1$ and
$x > 0$. -/
theorem meijerG_productWeight_im_eq_zero (m : ℕ) (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    (meijerG m 0 0 m (fun i ↦ i.elim0) (fun _ ↦ 0) (x : ℂ)).im = 0 := by
  rw [meijerG_productWeight_eq_expMellinIterC m hm hx]
  exact (expMellinIterC_ofReal_nonneg m x).1

/-- `productMeijerWeight m x` equals the real iterated multiplicative Mellin convolution
`expMellinIter m x` on $(0, \infty)$ ($m \ge 1$). -/
theorem productMeijerWeight_eq_expMellinIter (m : ℕ) (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    productMeijerWeight m x = expMellinIter m x := by
  rw [productMeijerWeight_def, meijerG_productWeight_eq_expMellinIterC m hm hx, expMellinIter]

/-- Nonnegativity of `productMeijerWeight m x` on $(0, \infty)$ ($m \ge 1$). -/
theorem productMeijerWeight_nonneg (m : ℕ) (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    0 ≤ productMeijerWeight m x := by
  rw [productMeijerWeight_eq_expMellinIter m hm hx]
  exact expMellinIter_nonneg m x

/-- Continuity of `productMeijerWeight m` on $(0, \infty)$ ($m \ge 1$). -/
theorem continuousOn_productMeijerWeight (m : ℕ) (hm : 1 ≤ m) :
    ContinuousOn (productMeijerWeight m) (Ioi 0) := by
  refine (Complex.continuous_re.comp_continuousOn (expMellinIterC_continuousOn m hm)).congr
    fun x hx ↦ ?_
  rw [productMeijerWeight_eq_expMellinIter m hm hx, expMellinIter]
  rfl

private lemma expMellinIter_pos_of_pos (m : ℕ) (hm : 1 ≤ m) :
    ∀ {x : ℝ}, 0 < x → 0 < expMellinIter m x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero =>
    intro x _
    rw [expMellinIter_one]
    exact Real.exp_pos (-x)
  | succ k ih =>
    intro x hx
    have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hcont : ContinuousOn (fun t : ℝ ↦
        t⁻¹ * (expMellinIter (k + 1) (x / t) * Real.exp (-t))) (Ioi 0) := fun t ht ↦ by
      have ht0 : 0 < t := ht
      have hsub := ((Complex.continuous_re.comp_continuousOn
        (expMellinIterC_continuousOn (k + 1) hk)).continuousAt
          (isOpen_Ioi.mem_nhds (div_pos hx ht0))).comp
          (continuousAt_const.div continuousAt_id ht0.ne')
      exact ((continuousAt_id.inv₀ ht0.ne').mul
        (hsub.mul (by fun_prop : Continuous fun u : ℝ ↦
          Real.exp (-u)).continuousAt)).continuousWithinAt
    have hint : IntegrableOn (fun t : ℝ ↦
        t⁻¹ * (expMellinIter (k + 1) (x / t) * Real.exp (-t))) (Ioi 0) := by
      let C₀ : ℝ := (2 * Real.pi)⁻¹ *
        ∫ t : ℝ, ‖(Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I)) ^ (k + 1)‖
      refine ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul (C₀ * x⁻¹)).mono'
        (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hnn := expMellinIter_nonneg (k + 1) (x / t)
      have hle : expMellinIter (k + 1) (x / t) ≤ C₀ * (x / t)⁻¹ := by
        have h1 := MeasureTheory.norm_mellinInv_le 1 (fun s : ℂ ↦ (Complex.Gamma s) ^ (k + 1))
          (div_pos hx ht0)
        rw [← eq_mellinInv_of_continuousOn_expMellinIterC hk
            (expMellinIterC_continuousOn (k + 1) hk) (div_pos hx ht0) zero_lt_one,
          expMellinIterC_eq_ofReal, Complex.norm_real, Real.norm_of_nonneg hnn,
          Real.rpow_neg_one] at h1
        exact h1.trans_eq (by dsimp [C₀]; ring)
      rw [Real.norm_of_nonneg
        (mul_nonneg (inv_nonneg.mpr ht0.le) (mul_nonneg hnn (Real.exp_pos _).le)), neg_one_mul]
      calc t⁻¹ * (expMellinIter (k + 1) (x / t) * Real.exp (-t))
          ≤ t⁻¹ * (C₀ * (x / t)⁻¹ * Real.exp (-t)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)
              (inv_nonneg.mpr ht0.le)
        _ = C₀ * x⁻¹ * Real.exp (-t) := by field_simp [ht0.ne', hx.ne']
    have hpos_fun : ∀ t ∈ Ioi (0 : ℝ),
        0 < t⁻¹ * (expMellinIter (k + 1) (x / t) * Real.exp (-t)) :=
      fun t ht ↦ mul_pos (inv_pos.mpr ht) (mul_pos (ih hk (div_pos hx ht)) (Real.exp_pos _))
    have hpos_int : 0 < ∫ t : ℝ in Ioi 0,
        t⁻¹ * (expMellinIter (k + 1) (x / t) * Real.exp (-t)) := by
      refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae ?_ hint).mpr ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact (hpos_fun t ht).le
      · have hsup : Ioi (0 : ℝ) ⊆ Function.support
            (fun t : ℝ ↦ t⁻¹ * (expMellinIter (k + 1) (x / t) * Real.exp (-t))) :=
          fun t ht ↦ (hpos_fun t ht).ne'
        rw [inter_comm, inter_eq_left.mpr hsup]; simp
    have hintC : IntegrableOn (fun t : ℝ ↦
        t⁻¹ • (expMellinIterC (k + 1) (x / t) * (Real.exp (-t) : ℂ))) (Ioi 0) := by
      refine (Complex.ofRealCLM.integrableOn_comp hint).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      simp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.real_smul,
        expMellinIterC_eq_ofReal]
      push_cast; rfl
    rw [expMellinIter, expMellinIterC_succ_succ, MeasureTheory.mellinMulConv_eq_integral,
      ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hintC]
    refine hpos_int.trans_eq (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_)
    simp only [Complex.reCLM_apply, Complex.real_smul,
      expMellinIterC_eq_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Strict positivity of `productMeijerWeight m x` for all $m \ge 1$ and $x > 0$. -/
theorem productMeijerWeight_pos (m : ℕ) (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    0 < productMeijerWeight m x := by
  rw [productMeijerWeight_eq_expMellinIter m hm hx]
  exact expMellinIter_pos_of_pos m hm hx

/-- Integrability and exact complex power moment of `productMeijerWeight m` on $(0, \infty)$ for
$m \ge 1$ and $0 < \mathrm{Re}(s)$:
$$\int_0^\infty x^{s - 1} G^{m,0}_{0,m}(-; \mathbf{0} \mid x)\,dx = \Gamma(s)^m.$$ -/
theorem hasMellin_productMeijerWeight (m : ℕ) (hm : 1 ≤ m) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun x : ℝ ↦ (productMeijerWeight m x : ℂ)) s ((Complex.Gamma s) ^ m) := by
  have hmell := hasMellin_expMellinIterC m hm hs
  refine ⟨hmell.1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi, ?_⟩
  · dsimp only
    rw [productMeijerWeight_eq_expMellinIter m hm hx, ← expMellinIterC_eq_ofReal]
  · rw [mellin, ← hmell.2, mellin]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [productMeijerWeight_eq_expMellinIter m hm hx, ← expMellinIterC_eq_ofReal]

/-- Real fractional moment ($r > -1$) of `productMeijerWeight m x` ($m \ge 1$):
$$\int_0^\infty x^r G^{m,0}_{0,m}(-; \mathbf{0} \mid x)\,dx = (\Gamma(r + 1))^m.$$ -/
theorem integral_Ioi_rpow_mul_productMeijerWeight (m : ℕ) (hm : 1 ≤ m) {r : ℝ} (hr : -1 < r) :
    (∫ x : ℝ in Ioi 0, x ^ r * productMeijerWeight m x) = (Real.Gamma (r + 1)) ^ m := by
  have hhas := hasMellin_productMeijerWeight m hm (s := ((r + 1 : ℝ) : ℂ)) (by simp; linarith)
  have hre : ((Complex.Gamma ((r + 1 : ℝ) : ℂ)) ^ m).re = (Real.Gamma (r + 1)) ^ m := by
    rw [Complex.Gamma_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← hre, ← hhas.2, mellin, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm _ hhas.1]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 < x := hx
  simp only [Complex.reCLM_apply, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_one, add_sub_cancel_right]
  rw [← Complex.ofReal_cpow hx0.le, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Integer power moment of `productMeijerWeight m x` ($m \ge 1$):
$$\int_0^\infty x^j G^{m,0}_{0,m}(-; \mathbf{0} \mid x)\,dx = (j!)^m.$$ -/
theorem integral_Ioi_pow_mul_productMeijerWeight (m j : ℕ) (hm : 1 ≤ m) :
    (∫ x : ℝ in Ioi 0, x ^ j * productMeijerWeight m x) = ((j.factorial : ℝ)) ^ m := by
  have h1 := integral_Ioi_rpow_mul_productMeijerWeight m hm (r := (j : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) j])
  rw [Real.Gamma_nat_eq_factorial] at h1
  refine h1.symm ▸ setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [Real.rpow_natCast]

/-- Integrability of $x^r G^{m,0}_{0,m}(-; \mathbf{0} \mid x)$ on $(0, \infty)$ for $m \ge 1$ and
$-1 < r$. -/
theorem integrableOn_Ioi_rpow_mul_productMeijerWeight (m : ℕ) (hm : 1 ≤ m) {r : ℝ}
    (hr : -1 < r) :
    IntegrableOn (fun x : ℝ ↦ x ^ r * productMeijerWeight m x) (Ioi 0) := by
  have hconv := (hasMellin_productMeijerWeight m hm (s := ((r + 1 : ℝ) : ℂ))
    (by simp; linarith)).1
  refine (Complex.reCLM.integrableOn_comp hconv).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hx0 : 0 < x := hx
  simp only [Function.comp_apply, Complex.reCLM_apply, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_one, add_sub_cancel_right]
  rw [← Complex.ofReal_cpow hx0.le, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Truncated moment integral representation of `productMeijerLower`: for $m \ge 1$, $j \ge 1$,
and $u > 0$,
$$\int_0^u x^{j - 1} G^{m,0}_{0,m}(-; \mathbf{0} \mid x)\,dx
  = G^{m,1}_{1,m+1}(1; \mathbf{j}, 0 \mid u).$$ -/
theorem integral_Ioo_pow_sub_one_mul_productMeijerWeight (m j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j)
    {u : ℝ} (hu : 0 < u) :
    (∫ x : ℝ in Ioo 0 u, x ^ (j - 1) * productMeijerWeight m x) = productMeijerLower m j u := by
  have hj_half_pos : 0 < (j : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hsec_idx : 1 + (m + 1) < 2 * (m + 1) := by omega
  have hsec := meijerG_productLower_sector hm hu.le
  have hσa : ∀ k : Fin 1, (((fun _ : Fin 1 ↦ (1 : ℂ)) k) - 1).re < (1 / 2 : ℝ) :=
    fun _ ↦ by norm_num
  have hσb : ∀ l : Fin m, (1 / 2 : ℝ) < (productLowerParams m j ⟨l.1, by omega⟩).re := fun l ↦ by
    simp only [productLowerParams_def, l.isLt, ↓reduceIte, Complex.natCast_re]
    linarith
  have hG_vert := meijerG_eq_verticalIntegral (m := m) (n := 1) (p := 1) (q := m + 1)
    le_rfl (Nat.le_succ m) hsec_idx (fun _ ↦ 1) (productLowerParams m j) hu0 hsec hσa hσb
  have hprod_G : ∀ x : ℝ, 0 < x →
      (productMeijerWeight m x : ℂ) =
        ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t : ℝ,
          (x : ℂ) ^ (-(((j : ℝ) - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            (Complex.Gamma ((((j : ℝ) - 1 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I)) ^ m := by
    intro x hx
    rw [productMeijerWeight_eq_expMellinIter m hm hx, ← expMellinIterC_eq_ofReal,
      eq_mellinInv_of_continuousOn_expMellinIterC hm (expMellinIterC_continuousOn m hm) hx
        (σ := (j : ℝ) - 1 / 2) hj_half_pos]
    have hflip := integral_neg_eq_self (fun t : ℝ ↦
      (x : ℂ) ^ (-((((j : ℝ) - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) •
        (Complex.Gamma ((((j : ℝ) - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ m) volume
    rw [mellinInv, one_div, Complex.real_smul, ← hflip]
    push_cast; congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [smul_eq_mul]
    congr 1
    · congr 1; ring
    · congr 2; ring
  let G_f : ℝ → ℝ → ℂ := fun x t ↦
    (x : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I - 1) *
      (Complex.Gamma (((j : ℂ) - (1 / 2 : ℂ)) - (t : ℂ) * Complex.I)) ^ m
  have hnorm_t : Integrable (fun t : ℝ ↦
      ‖(Complex.Gamma (((j : ℂ) - (1 / 2 : ℂ)) - (t : ℂ) * Complex.I)) ^ m‖) volume := by
    refine (verticalIntegrable_Gamma_pow m hm hj_half_pos).norm.comp_neg.congr
      (Eventually.of_forall fun t ↦ ?_)
    dsimp only; congr 3; push_cast; ring
  have hnorm_x_Ioc : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (Ioc 0 u) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := u) (r := -(1 / 2 : ℝ))
      (by norm_num)).1
  have hnorm_x : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (Ioo 0 u) volume :=
    hnorm_x_Ioc.mono_set Ioo_subset_Ioc_self
  have hmem_prod :
      ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioo 0 u)).prod (volume : Measure ℝ)), p.1 ∈ Ioo 0 u := by
    change ((volume.restrict (Ioo 0 u)).prod (volume : Measure ℝ))
      {p : ℝ × ℝ | p.1 ∉ Ioo 0 u} = 0
    have hset : {p : ℝ × ℝ | p.1 ∉ Ioo 0 u} = (Ioo 0 u)ᶜ ×ˢ univ := by ext; simp
    rw [hset, Measure.prod_prod]; simp
  have hF_meas : AEStronglyMeasurable (Function.uncurry G_f)
      ((volume.restrict (Ioo 0 u)).prod volume) := by
    have h1_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        (p.1 : ℂ) ^ ((1 / 2 : ℂ) + (p.2 : ℂ) * Complex.I - 1))
        ((volume.restrict (Ioo 0 u)).prod volume) := by
      have hmeas_exp : Measurable (fun p : ℝ × ℝ ↦
          Complex.exp ((Real.log p.1 : ℂ) * ((1 / 2 : ℂ) + (p.2 : ℂ) * Complex.I - 1))) := by
        fun_prop
      refine hmeas_exp.aestronglyMeasurable.congr ?_
      filter_upwards [hmem_prod] with p hp
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.1.ne'),
        Complex.ofReal_log hp.1.le]
    have h2_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        (Complex.Gamma (((j : ℂ) - (1 / 2 : ℂ)) - (p.2 : ℂ) * Complex.I)) ^ m)
        ((volume.restrict (Ioo 0 u)).prod volume) := by
      have hc : Continuous (fun t : ℝ ↦
          (Complex.Gamma (((j : ℂ) - (1 / 2 : ℂ)) - (t : ℂ) * Complex.I)) ^ m) := by
        refine continuous_iff_continuousAt.mpr fun t ↦ ?_
        have han : AnalyticAt ℂ (fun s : ℂ ↦ (Complex.Gamma s) ^ m)
            (((j : ℂ) - (1 / 2 : ℂ)) - (t : ℂ) * Complex.I) :=
          (analyticAt_Gamma_of_ne_neg_nat fun r hr ↦ by
            have hre := congrArg Complex.re hr
            simp only [Complex.sub_re, Complex.natCast_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, mul_zero, Complex.I_im, mul_one, Complex.neg_re] at hre
            norm_num at hre
            linarith [Nat.cast_nonneg (α := ℝ) r]).pow m
        have hlin : Continuous (fun u_t : ℝ ↦
            ((j : ℂ) - (1 / 2 : ℂ)) - (u_t : ℂ) * Complex.I) := by fun_prop
        exact ContinuousAt.comp (g := fun s : ℂ ↦ (Complex.Gamma s) ^ m)
          (f := fun u_t : ℝ ↦ ((j : ℂ) - (1 / 2 : ℂ)) - (u_t : ℂ) * Complex.I)
          han.continuousAt hlin.continuousAt
      exact (hc.comp continuous_snd).aestronglyMeasurable
    exact h1_meas.mul h2_meas
  have hF_int : Integrable (Function.uncurry G_f) ((volume.restrict (Ioo 0 u)).prod volume) := by
    refine (hnorm_x.integrable.mul_prod hnorm_t).mono' hF_meas ?_
    filter_upwards [hmem_prod] with p hp
    change ‖G_f p.1 p.2‖ ≤ p.1 ^ (-(1 / 2 : ℝ)) *
      ‖(Complex.Gamma (((j : ℂ) - (1 / 2 : ℂ)) - (p.2 : ℂ) * Complex.I)) ^ m‖
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp.1]
    have hre : ((1 / 2 : ℂ) + (p.2 : ℂ) * Complex.I - 1).re = -(1 / 2 : ℝ) := by
      simp; norm_num
    rw [hre]
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hLHS : ((∫ x : ℝ in Ioo 0 u, x ^ (j - 1) * productMeijerWeight m x : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ x : ℝ in Ioo 0 u, ∫ t : ℝ, G_f x t := by
    have hint_real : IntegrableOn (fun x : ℝ ↦ x ^ (j - 1) * productMeijerWeight m x) (Ioo 0 u) :=
      (integrableOn_Ioi_rpow_mul_productMeijerWeight m hm (r := ((j - 1 : ℕ) : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) (j - 1)])).congr_fun
        (fun x _ ↦ by rw [Real.rpow_natCast]) measurableSet_Ioi |>.mono_set
        Ioo_subset_Ioi_self
    rw [← Complex.ofRealCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint_real,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hx0 : 0 < x := hx.1
    change Complex.ofRealCLM (x ^ (j - 1) * productMeijerWeight m x) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t : ℝ, G_f x t
    rw [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow, hprod_G x hx0,
      ← mul_assoc, mul_comm ((x : ℂ) ^ (j - 1)), mul_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only [G_f]
    rw [← mul_assoc, ← Complex.cpow_natCast (x : ℂ) (j - 1),
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx0.ne')]
    congr 2
    · rw [Nat.cast_sub hj, Nat.cast_one]; push_cast; ring
    · congr 1; push_cast; ring
  have hRHS : ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t : ℝ, ∫ x : ℝ in Ioo 0 u, G_f x t =
      meijerG m 1 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j) (u : ℂ) := by
    rw [hG_vert]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have heq_pt : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
    change ∫ x : ℝ in Ioo 0 u, G_f x t =
      meijerGIntegrand m 1 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j) (u : ℂ)
        (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
    rw [heq_pt]
    set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    have hpull : (∫ x : ℝ in Ioo 0 u, G_f x t) =
        (∫ x : ℝ in Ioo 0 u, (x : ℂ) ^ (s - 1)) *
          (Complex.Gamma (((j : ℂ) - (1 / 2 : ℂ)) - (t : ℂ) * Complex.I)) ^ m := by
      simp only [G_f, s, integral_mul_const]
    have hs_pos : 0 < s.re := by simp [s]
    have hs_not_neg : ∀ r : ℕ, s ≠ -(r : ℂ) := fun r hr ↦ by
      have hre := congrArg Complex.re hr
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      linarith [hs_pos, Nat.cast_nonneg (α := ℝ) r]
    have hs_ne : s ≠ 0 := by simpa using hs_not_neg 0
    have hint_cpow : (∫ x : ℝ in Ioo 0 u, (x : ℂ) ^ (s - 1)) = (u : ℂ) ^ s / s := by
      have hderiv : ∀ x ∈ Ioo (0 : ℝ) u, HasDerivAt
          (fun r : ℝ ↦ (r : ℂ) ^ s / s) ((x : ℂ) ^ (s - 1)) x := fun x hx ↦ by
        have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
        have hd_log : HasDerivAt (fun r : ℝ ↦ (Real.log r : ℂ)) ((x : ℂ)⁻¹) x := by
          rw [← Complex.ofReal_inv]
          exact (Real.hasDerivAt_log hx.1.ne').ofReal_comp
        have hd_exp : HasDerivAt (fun r : ℝ ↦ Complex.exp ((Real.log r : ℂ) * s) / s)
            ((x : ℂ) ^ (s - 1)) x := by
          refine ((hd_log.mul_const s).cexp.div_const s).congr_deriv ?_
          rw [Complex.ofReal_log hx.1.le, ← Complex.cpow_def_of_ne_zero hx_ne,
            ← mul_assoc, mul_div_cancel_right₀ _ hs_ne,
            Complex.cpow_sub _ _ hx_ne, Complex.cpow_one, div_eq_mul_inv]
        refine hd_exp.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioi.mem_nhds hx.1] with r hr
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
          Complex.ofReal_log hr.le]
      have hi : IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ (s - 1)) volume 0 u := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le]
        refine hnorm_x_Ioc.mono' ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable (fun x hx ↦ ?_) measurableSet_Ioc
          exact (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
            (Or.inl (by simp [hx.1]))).continuousWithinAt
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
          have hre : (s - 1).re = -(1 / 2 : ℝ) := by simp [s]; norm_num
          rw [hre]
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hu.le]
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hu hderiv hi ?_ ?_).trans
        (sub_zero _)
      · have h0 : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ s) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hnorm_eq : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ‖(r : ℂ) ^ s‖ = r ^ (1 / 2 : ℝ) := by
            filter_upwards [self_mem_nhdsWithin] with r hr
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hr]; simp [s]
          have hlim : Tendsto (fun r : ℝ ↦ r ^ (1 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
            have hc : ContinuousAt (fun r : ℝ ↦ r ^ (1 / 2 : ℝ)) 0 :=
              (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt
            simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
              hc.tendsto.mono_left nhdsWithin_le_nhds
          exact hlim.congr' (hnorm_eq.mono fun _ h ↦ h.symm)
        simpa [zero_div] using h0.div_const s
      · exact ((ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
          (Or.inl (by simp [hu]))).div_const s).continuousWithinAt
    rw [hpull, hint_cpow, meijerGIntegrand_productLower_eq m j (u : ℂ) hs_not_neg]
    have hjs : (j : ℂ) - s = ((j : ℂ) - (1 / 2 : ℂ)) - (t : ℂ) * Complex.I := by
      dsimp [s]; ring
    rw [hjs]; ring
  rw [productMeijerLower_def, ← hRHS, ← hswap, ← hLHS, Complex.ofReal_re]

/-- Truncated moment integral on $(0, u)$ in degree $j$: for $m \ge 1$ and $u > 0$,
$$\int_0^u x^j G^{m,0}_{0,m}(-; \mathbf{0} \mid x)\,dx
  = G^{m,1}_{1,m+1}(1; \mathbf{j + 1}, 0 \mid u).$$ -/
theorem integral_Ioo_pow_mul_productMeijerWeight (m j : ℕ) (hm : 1 ≤ m) {u : ℝ} (hu : 0 < u) :
    (∫ x : ℝ in Ioo 0 u, x ^ j * productMeijerWeight m x) = productMeijerLower m (j + 1) u := by
  simpa using integral_Ioo_pow_sub_one_mul_productMeijerWeight m (j + 1) hm (Nat.succ_pos j) hu

/-- Nonnegativity of `productMeijerLower m j x` for $m \ge 1$, $j \ge 1$, and $x > 0$. -/
theorem productMeijerLower_nonneg (m j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) {x : ℝ} (hx : 0 < x) :
    0 ≤ productMeijerLower m j x := by
  rw [← integral_Ioo_pow_sub_one_mul_productMeijerWeight m j hm hj hx]
  exact setIntegral_nonneg measurableSet_Ioo fun t ht ↦
    mul_nonneg (pow_nonneg ht.1.le _) (productMeijerWeight_nonneg m hm ht.1)

/-- Complement identity for the product-Ginibre Meijer $G$-functions:
$$G^{m,1}_{1,m+1}(1; \mathbf{j}, 0 \mid x) + G^{m+1,0}_{1,m+1}(1; 0, \mathbf{j} \mid x)
  = ((j - 1)!)^m$$
for all $m \ge 1$, $j \ge 1$, and $x > 0$. -/
theorem productMeijerLower_add_productMeijerUpper (m j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j)
    {x : ℝ} (hx : 0 < x) :
    productMeijerLower m j x + productMeijerUpper m j x = (((j - 1).factorial : ℝ)) ^ m := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hx_arg : (x : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hx.le
  have hsec_idx : 0 + m < 2 * (m + 0) := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsec : |(x : ℂ).arg| <
      ((((m : ℝ) + ((0 : ℕ) : ℝ)) - (((0 : ℕ) : ℝ) + (m : ℝ)) / 2) * Real.pi) := by
    rw [hx_arg, abs_zero]
    exact mul_pos (by push_cast; linarith) Real.pi_pos
  have hperm : meijerG (m + 1) 0 1 (m + 1) (fun _ ↦ 1) (productUpperParams m j) (x : ℂ) =
      meijerG (m + 1) 0 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j) (x : ℂ) := by
    have hsec_idx' : 1 + (m + 1) < 2 * ((m + 1) + 0) := by omega
    have hsec' : |(x : ℂ).arg| <
        ((((m + 1 : ℕ) : ℝ) + ((0 : ℕ) : ℝ)) -
          (((1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ)) / 2) * Real.pi := by
      rw [hx_arg, abs_zero]
      exact mul_pos (by push_cast; linarith) Real.pi_pos
    have hσa : ∀ k : Fin 0, ((fun _ : Fin 1 ↦ (1 : ℂ)) ⟨k.1, by omega⟩ - 1).re < -(1 : ℝ) :=
      fun k ↦ k.elim0
    have hσbU : ∀ l : Fin (m + 1), -(1 : ℝ) < (productUpperParams m j l).re := fun l ↦ by
      dsimp [productUpperParams]; split_ifs <;> simp; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hσbL : ∀ l : Fin (m + 1), -(1 : ℝ) < (productLowerParams m j l).re := fun l ↦ by
      rw [productLowerParams_def]; split_ifs <;> simp; linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [meijerG_eq_verticalIntegral (Nat.zero_le 1) le_rfl hsec_idx' _ _ hx0 hsec' hσa hσbU,
      meijerG_eq_verticalIntegral (Nat.zero_le 1) le_rfl hsec_idx' _ _ hx0 hsec' hσa hσbL]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [meijerGIntegrand_apply, meijerGIntegrand_apply, meijerGKernel_of_le (Nat.zero_le 1) le_rfl,
      meijerGKernel_of_le (Nat.zero_le 1) le_rfl]
    congr 1
    refine congrArg₂ (· * ·) ?_ (by simp)
    rw [Fin.prod_univ_zero, mul_one, mul_one]
    have hm0 : m ≠ 0 := by omega
    have hm_pos_nat : 0 < m := by omega
    let swap0m : Fin (m + 1) → Fin (m + 1) := fun i ↦
      if i.1 = 0 then ⟨m, Nat.lt_succ_self m⟩
      else if i.1 = m then ⟨0, Nat.succ_pos m⟩ else i
    have hinv : Function.LeftInverse swap0m swap0m := fun ⟨i, hi⟩ ↦ by
      by_cases hi0 : i = 0
      · subst hi0; ext; simp [swap0m, hm0]
      · by_cases him : i = m
        · subst him; ext; simp [swap0m, hi0]
        · ext; simp [swap0m, hi0, him]
    let e : Fin (m + 1) ≃ Fin (m + 1) := ⟨swap0m, swap0m, hinv, hinv⟩
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
    by_cases hi0 : i = 0
    · subst hi0; simp [productUpperParams, productLowerParams_def, e, swap0m, hm0, hm_pos_nat]
    · by_cases him : i = m
      · subst him; simp [productUpperParams, productLowerParams_def, e, swap0m, hi0]
      · have hlt : i < m := by omega
        simp [productUpperParams, productLowerParams_def, e, swap0m, hi0, him, hlt]
  have hcont := meijerG_add_contiguous_zero_one (m := m) (n := 0) (p := 0) (q := m)
    le_rfl le_rfl (fun _ ↦ 1) (productLowerParams m j) rfl
    (by simp [productLowerParams_def]) (fun l _ ↦ l.elim0)
    (fun l r heq ↦ by
      simp only [productLowerParams_def, l.isLt, ↓reduceIte] at heq
      have hre := congrArg Complex.re heq
      simp only [Complex.sub_re, Complex.one_re, Complex.natCast_re] at hre
      push_cast at hre
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith [Nat.cast_nonneg (α := ℝ) r])
    (isMeijerGDomain_succ_left_iff.mpr (isMeijerGDomain_iff.mpr ⟨hx0, Or.inl ⟨hsec_idx, hsec⟩⟩))
  have hprod_eval : ((∏ l : Fin m, Complex.Gamma (productLowerParams m j ⟨l.1, by omega⟩)) *
      ∏ l : Fin 0, Complex.Gamma (1 - (fun _ : Fin 1 ↦ (1 : ℂ)) ⟨l.1, by omega⟩)) *
      ((∏ l : Fin (m + 1 - m),
          (Complex.Gamma (1 - productLowerParams m j ⟨m + l.1, by omega⟩))⁻¹) *
        ∏ l : Fin (0 + 1 - 0),
          (Complex.Gamma ((fun _ : Fin 1 ↦ (1 : ℂ)) ⟨0 + l.1, by omega⟩))⁻¹) =
      (((j - 1).factorial : ℝ) : ℂ) ^ m := by
    have hp1 : (∏ l : Fin m, Complex.Gamma (productLowerParams m j ⟨l.1, by omega⟩)) =
        (Complex.Gamma (j : ℂ)) ^ m := by
      calc (∏ l : Fin m, Complex.Gamma (productLowerParams m j ⟨l.1, by omega⟩))
          = ∏ _ : Fin m, Complex.Gamma (j : ℂ) :=
            Finset.prod_congr rfl fun l _ ↦ by simp [productLowerParams_def, l.isLt]
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hp2 : (∏ l : Fin 0,
        Complex.Gamma (1 - (fun _ : Fin 1 ↦ (1 : ℂ)) ⟨l.1, by omega⟩)) = 1 :=
      Fin.prod_univ_zero _
    have hp3 : (∏ l : Fin (m + 1 - m),
          (Complex.Gamma (1 - productLowerParams m j ⟨m + l.1, by omega⟩))⁻¹) = 1 := by
      let e : Fin (m + 1 - m) ≃ Fin 1 := finCongr (by omega)
      rw [← Equiv.prod_comp e.symm, Fin.prod_univ_one]; simp [productLowerParams_def]
    have hp4 : (∏ l : Fin (0 + 1 - 0),
        (Complex.Gamma ((fun _ : Fin 1 ↦ (1 : ℂ)) ⟨0 + l.1, by omega⟩))⁻¹) = 1 := by
      rw [Fin.prod_univ_one]; simp
    have hj1 : (j : ℂ) = ((j - 1 : ℕ) : ℂ) + 1 := by rw [Nat.cast_sub hj, Nat.cast_one]; ring
    rw [hp1, hp2, hp3, hp4, mul_one, mul_one, mul_one, hj1, Complex.Gamma_nat_eq_factorial]
    push_cast; rfl
  rw [hprod_eval] at hcont
  rw [productMeijerLower_def, productMeijerUpper_def, hperm, ← Complex.add_re, hcont]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Upper-tail moment integral representation of `productMeijerUpper`: for $m \ge 1$, $j \ge 1$,
and $x > 0$,
$$\int_x^\infty t^{j - 1} G^{m,0}_{0,m}(-; \mathbf{0} \mid t)\,dt
  = G^{m+1,0}_{1,m+1}(1; 0, \mathbf{j} \mid x).$$ -/
theorem integral_Ioi_pow_sub_one_mul_productMeijerWeight_eq_productMeijerUpper
    (m j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) {x : ℝ} (hx : 0 < x) :
    (∫ t : ℝ in Ioi x, t ^ (j - 1) * productMeijerWeight m t) = productMeijerUpper m j x := by
  let f : ℝ → ℝ := fun t ↦ t ^ (j - 1) * productMeijerWeight m t
  have hf_int : IntegrableOn f (Ioi 0) :=
    (integrableOn_Ioi_rpow_mul_productMeijerWeight m hm (r := ((j - 1 : ℕ) : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) (j - 1)])).congr_fun
      (fun t _ ↦ by dsimp only [f]; rw [Real.rpow_natCast]) measurableSet_Ioi
  have hsplit : (∫ t : ℝ in Ioc 0 x, f t) + (∫ t : ℝ in Ioi x, f t) = ∫ t : ℝ in Ioi 0, f t := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hf_int.mono_set Ioc_subset_Ioi_self) (hf_int.mono_set (Ioi_subset_Ioi hx.le)),
      Ioc_union_Ioi_eq_Ioi hx.le]
  have hlow : (∫ t : ℝ in Ioc 0 x, f t) = productMeijerLower m j x := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact integral_Ioo_pow_sub_one_mul_productMeijerWeight m j hm hj hx
  have hfull : (∫ t : ℝ in Ioi 0, f t) = (((j - 1).factorial : ℝ)) ^ m :=
    integral_Ioi_pow_mul_productMeijerWeight m (j - 1) hm
  have hsum := productMeijerLower_add_productMeijerUpper m j hm hj hx
  linarith

/-- Upper-tail moment integral in degree $j$: for $m \ge 1$ and $x > 0$,
$$\int_x^\infty t^j G^{m,0}_{0,m}(-; \mathbf{0} \mid t)\,dt
  = G^{m+1,0}_{1,m+1}(1; 0, \mathbf{j + 1} \mid x).$$ -/
theorem integral_Ioi_pow_mul_productMeijerWeight_eq_productMeijerUpper
    (m j : ℕ) (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    (∫ t : ℝ in Ioi x, t ^ j * productMeijerWeight m t) = productMeijerUpper m (j + 1) x := by
  simpa using integral_Ioi_pow_sub_one_mul_productMeijerWeight_eq_productMeijerUpper
    m (j + 1) hm (Nat.succ_pos j) hx

/-- Nonnegativity of `productMeijerUpper m j x` for $m \ge 1$, $j \ge 1$, and $x > 0$. -/
theorem productMeijerUpper_nonneg (m j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) {x : ℝ} (hx : 0 < x) :
    0 ≤ productMeijerUpper m j x := by
  rw [← integral_Ioi_pow_sub_one_mul_productMeijerWeight_eq_productMeijerUpper m j hm hj hx]
  exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (pow_nonneg (hx.trans ht).le _) (productMeijerWeight_nonneg m hm (hx.trans ht))

/-- Closed-form specialization `productMeijerWeight 1 x = exp (-x)` on $(0, \infty)$. -/
theorem productMeijerWeight_one {x : ℝ} (hx : 0 < x) :
    productMeijerWeight 1 x = Real.exp (-x) := by
  rw [productMeijerWeight_eq_expMellinIter 1 le_rfl hx, expMellinIter_one]

/-- Squared specialization `productMeijerWeight 1 (x ^ 2) = exp (-x ^ 2)` for $x \ne 0$. -/
theorem productMeijerWeight_one_sq {x : ℝ} (hx : x ≠ 0) :
    productMeijerWeight 1 (x ^ 2) = Real.exp (-(x ^ 2)) :=
  productMeijerWeight_one (sq_pos_of_ne_zero hx)

/-- Single-factor specialization of `productMeijerLower`:
$$G^{1,1}_{1,2}(1; j, 0 \mid x) = (j - 1)!\, P(j, x)$$
for all $j \ge 1$ and $x > 0$. -/
theorem productMeijerLower_one_eq_regularizedGamma (j : ℕ) (hj : 1 ≤ j) {x : ℝ} (hx : 0 < x) :
    productMeijerLower 1 j x = ((j - 1).factorial : ℝ) * TauCeti.regularizedGamma j x := by
  have h1 := integral_Ioo_pow_sub_one_mul_productMeijerWeight 1 j le_rfl hj hx
  have hgam : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hj, Nat.cast_one]; ring
  have hreal_gam : Real.Gamma (j : ℝ) = ((j - 1).factorial : ℝ) := by
    rw [hgam, Real.Gamma_nat_eq_factorial]
  have hlow := TauCeti.lowerIncompleteGamma_eq_integral (s := (j : ℝ)) hx.le
  rw [TauCeti.regularizedGamma_eq_div, hreal_gam,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
    ← h1, hlow, intervalIntegral.integral_of_le hx.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [productMeijerWeight_one ht.1, ← Real.rpow_natCast t (j - 1)]
  congr 1; congr 1; rw [Nat.cast_sub hj, Nat.cast_one]

/-- Single-factor specialization of `productMeijerUpper`:
$$G^{2,0}_{1,2}(1; 0, j \mid x) = (j - 1)!\, Q(j, x)$$
for all $j \ge 1$ and $x > 0$. -/
theorem productMeijerUpper_one_eq_regularizedUpperGamma (j : ℕ) (hj : 1 ≤ j) {x : ℝ} (hx : 0 < x) :
    productMeijerUpper 1 j x = ((j - 1).factorial : ℝ) * Real.regularizedUpperGamma j x := by
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hsum := productMeijerLower_add_productMeijerUpper 1 j le_rfl hj hx
  rw [pow_one, productMeijerLower_one_eq_regularizedGamma j hj hx] at hsum
  rw [Real.regularizedUpperGamma_eq_one_sub hj0]
  linarith

/-! ### Section 4: Uniform vertical bound, small-argument asymptotics, and $m = 0$ residues -/

/-- Uniform vertical-line power bound for `productMeijerLower`: for every $m \ge 1$, there is a
constant $C > 0$ independent of $j$ and $x$ such that
$G^{m,1}_{1,m+1}(1; \mathbf{j}, 0 \mid x) \le C x^{j - 1/2}$ for all $j \ge 1$ and $x > 0$. -/
theorem productMeijerLower_le_const_mul_rpow (m : ℕ) (hm : 1 ≤ m) :
    ∃ C > 0, ∀ j ≥ 1, ∀ x > 0,
      productMeijerLower m j x ≤ C * x ^ ((j : ℝ) - 1 / 2) := by
  let g₀ : ℝ → ℝ := fun t ↦ ‖(Complex.Gamma ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)) ^ m‖
  have hg₀_int : Integrable g₀ volume := by
    refine (verticalIntegrable_Gamma_pow m hm (σ := 1 / 2) (by norm_num)).norm.comp_neg.congr
      (Eventually.of_forall fun t ↦ ?_)
    dsimp only [g₀]; congr 3; push_cast; ring
  let C : ℝ := max 1 (Real.pi⁻¹ * ∫ t : ℝ, g₀ t)
  refine ⟨C, lt_max_of_lt_left zero_lt_one, fun j hj x hx ↦ ?_⟩
  set σ : ℝ := (j : ℝ) - 1 / 2
  have hj_real : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hσ_half : 1 / 2 ≤ σ := by dsimp [σ]; linarith
  have hσ_pos : 0 < σ := by linarith
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hsec_idx : 1 + (m + 1) < 2 * (m + 1) := by omega
  have hsec := meijerG_productLower_sector hm hx.le
  have hσa : ∀ k : Fin 1, (((fun _ : Fin 1 ↦ (1 : ℂ)) k) - 1).re < σ := fun _ ↦ by simp [hσ_pos]
  have hσb : ∀ l : Fin m, σ < (productLowerParams m j ⟨l.1, by omega⟩).re := fun l ↦ by
    simp only [productLowerParams_def, l.isLt, ↓reduceIte, Complex.natCast_re, σ]; linarith
  have hσb_ne : ∀ (l : Fin m) (r : ℕ),
      σ ≠ (productLowerParams m j ⟨l.1, by omega⟩ + (r : ℂ)).re := fun l r heq ↦ by
    have := hσb l
    simp only [Complex.add_re, Complex.natCast_re] at heq
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hvert := meijerG_eq_verticalIntegral (m := m) (n := 1) (p := 1) (q := m + 1)
    le_rfl (Nat.le_succ m) hsec_idx (fun _ ↦ 1) (productLowerParams m j) hx0 hsec hσa hσb
  let F : ℝ → ℂ := fun t ↦
    meijerGIntegrand m 1 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j) (x : ℂ)
      ((σ : ℂ) + (t : ℂ) * Complex.I)
  have hF_int : Integrable F volume :=
    integrable_meijerGIntegrand_vertical le_rfl (Nat.le_succ m) (fun _ ↦ 1)
      (productLowerParams m j) hx0 hsec hσa hσb_ne
  have hF_le : ∀ t : ℝ, ‖F t‖ ≤ (2 * x ^ σ) * g₀ t := fun t ↦ by
    set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hs_re : s.re = σ := by simp [s]
    have hs_not_neg : ∀ r : ℕ, s ≠ -(r : ℂ) := fun r hr ↦ by
      have hre := congrArg Complex.re hr
      simp only [hs_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) r]
    have hs_norm : (1 / 2 : ℝ) ≤ ‖s‖ :=
      hσ_half.trans (hs_re.symm.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s)))
    have hinv_le : ‖s‖⁻¹ ≤ 2 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hs_norm
      norm_num at h; exact h
    have hjs : (j : ℂ) - s = (1 / 2 : ℂ) - (t : ℂ) * Complex.I := by
      dsimp [s, σ]; push_cast; ring
    have hF_eq : F t = (x : ℂ) ^ s * (Complex.Gamma ((j : ℂ) - s)) ^ m / s :=
      meijerGIntegrand_productLower_eq m j (x : ℂ) hs_not_neg
    rw [hF_eq, hjs, div_eq_mul_inv, norm_mul, norm_mul, norm_inv,
      Complex.norm_cpow_eq_rpow_re_of_pos hx, hs_re]
    calc x ^ σ * g₀ t * ‖s‖⁻¹
        ≤ x ^ σ * g₀ t * 2 :=
          mul_le_mul_of_nonneg_left hinv_le (mul_nonneg (Real.rpow_nonneg hx.le _) (norm_nonneg _))
      _ = (2 * x ^ σ) * g₀ t := by ring
  calc productMeijerLower m j x
      = (meijerG m 1 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j) (x : ℂ)).re := rfl
    _ ≤ ‖meijerG m 1 1 (m + 1) (fun _ ↦ 1) (productLowerParams m j) (x : ℂ)‖ :=
        Complex.re_le_norm _
    _ = (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, F t‖ := by
        rw [hvert, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    _ ≤ (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖F t‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm F) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ∫ t : ℝ, (2 * x ^ σ) * g₀ t :=
        mul_le_mul_of_nonneg_left (integral_mono hF_int.norm (hg₀_int.const_mul _) hF_le)
          (by positivity)
    _ = (Real.pi⁻¹ * ∫ t : ℝ, g₀ t) * x ^ σ := by
        rw [integral_const_mul]; field_simp [Real.pi_ne_zero]
    _ ≤ C * x ^ σ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx.le _)

private lemma tendsto_ofReal_sector_zero :
    Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] (0 : ℝ))
      (nhdsWithin 0 {z : ℂ | z ≠ 0 ∧ |z.arg| ≤ 0}) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun _ (hx : 0 < _) ↦
      ⟨Complex.ofReal_ne_zero.mpr hx.ne', by rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]⟩)

/-- Small-argument asymptotic of `productMeijerLower` at $m = 1$: for every $j \ge 1$,
$$G^{1,1}_{1,2}(1; j, 0 \mid x) - \frac{x^j}{j} = O(x^{j + 1}) \qquad (x \to 0^+).$$ -/
theorem productMeijerLower_sub_leading_isBigO_one (j : ℕ) (hj : 1 ≤ j) :
    (fun x : ℝ ↦ productMeijerLower 1 j x - x ^ j / (j : ℝ)) =O[𝓝[>] 0]
      (fun x : ℝ ↦ x ^ (j + 1)) := by
  have hC := (Complex.reCLM.isBigO_comp _ _).trans
    ((meijerG_productLower_sub_leading_isBigO_one j hj
      (by positivity : (0 : ℝ) < Real.pi / 2)).comp_tendsto tendsto_ofReal_sector_zero)
  refine hC.congr' (eventually_mem_nhdsWithin.mono fun x _ ↦ ?_)
    (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ ?_)
  · simp only [Function.comp_apply, Complex.reCLM_apply, productMeijerLower_def, Complex.sub_re]
    congr 1
    rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  · simp only [Function.comp_apply, Complex.norm_real, Real.norm_of_nonneg hx.le]

/-- Small-argument asymptotic of `productMeijerLower` for $m \ge 2$ and $j \ge 1$:
$$G^{m,1}_{1,m+1}(1; \mathbf{j}, 0 \mid x)
  - \frac{(-1)^{m - 1}}{j (m - 1)!} (\log x)^{m - 1} x^j
  = O\bigl((\log x)^{m - 2} x^j\bigr) \qquad (x \to 0^+).$$ -/
theorem productMeijerLower_sub_leading_isBigO_ge_two (m j : ℕ) (hm : 2 ≤ m) (hj : 1 ≤ j) :
    (fun x : ℝ ↦ productMeijerLower m j x -
        (-1 : ℝ) ^ (m - 1) / ((j : ℝ) * ((m - 1).factorial : ℝ)) *
          (Real.log x) ^ (m - 1) * x ^ j) =O[𝓝[>] 0]
      (fun x : ℝ ↦ (Real.log x) ^ (m - 2) * x ^ j) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC := (Complex.reCLM.isBigO_comp _ _).trans
    ((meijerG_productLower_sub_leading_isBigO_ge_two m j hm hj
      (by positivity : (0 : ℝ) < (m : ℝ) * Real.pi / 2)).comp_tendsto tendsto_ofReal_sector_zero)
  refine (hC.trans (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)).congr'
    (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ ?_) EventuallyEq.rfl
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [Function.comp_apply, one_mul, ← Complex.ofReal_log hx.le]
    rw [show (Real.log x : ℂ) ^ (m - 2) * (x : ℂ) ^ j =
        (((Real.log x) ^ (m - 2) * x ^ j : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]
  · simp only [Function.comp_apply, Complex.reCLM_apply, productMeijerLower_def, Complex.sub_re,
      ← Complex.ofReal_log hx.le]
    congr 1
    rw [show (-1 : ℂ) ^ (m - 1) / ((j : ℂ) * ((m - 1).factorial : ℂ)) *
        (Real.log x : ℂ) ^ (m - 1) * (x : ℂ) ^ j =
        ((((-1 : ℝ) ^ (m - 1) / ((j : ℝ) * ((m - 1).factorial : ℝ)) *
          (Real.log x) ^ (m - 1) * x ^ j : ℝ)) : ℂ) by push_cast; rfl, Complex.ofReal_re]

end Papers.arxiv_2206_08815
