module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Moshaiov, "An elementary proof of the
   rationality of $\zeta(2n)/\pi^{2n}$", arXiv:2203.13930 (v1),
   https://arxiv.org/abs/2203.13930v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2203_13930.SymmetricPolynomials

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots

/-!
# Polynomial Factorization and Cotangent Elementary Symmetric Polynomials

This module formalizes the complex polynomial factorization and Vieta coefficient evaluation in
Tom Moshaiov's proof of Euler's formula for $\zeta(2k)$ (`arXiv:2203.13930v1`):

* For $n \ge 1$, the polynomial
  $$f_n(z) = \sum_{j=0}^n \binom{2n}{2j} z^{2j} = \frac{1}{2}\left[(z+1)^{2n} + (z-1)^{2n}\right]$$
  has the $2n$ distinct complex roots $i \cot\left(\frac{2\ell - 1}{4n}\pi\right)$ for
  $\ell = 1, \dots, 2n$;
* Pairing $\ell$ with $2n + 1 - \ell$ yields the quadratic factorization
  $$f_n(z) = \prod_{\ell=1}^n \left(z^2 + \cot^2\left(\frac{2\ell - 1}{4n}\pi\right)\right);$$
* Extracting the coefficient of $z^{2n - 2k}$ gives the elementary symmetric polynomial identity
  $$\tilde{P}_k(n) = e_k\!\left(\cot^2\left(\frac{1}{4n}\pi\right), \dots,
    \cot^2\left(\frac{2n-1}{4n}\pi\right)\right) = \binom{2n}{2k}.$$

## Main declarations

* `Papers.arxiv_2203_13930.cotNodeAngle`: the angle $\theta_\ell = \frac{2\ell - 1}{4n}\pi$.
* `Papers.arxiv_2203_13930.cotNodeSq`: the squared cotangent nodes
  $t_i = \cot^2\left(\frac{2i + 1}{4n}\pi\right)$ for $i \in \mathrm{Fin}\, n$.
* `Papers.arxiv_2203_13930.evenBinomPoly`: the polynomial
  $\sum_{j=0}^n \binom{2n}{2j} X^{2j}$.
* `Papers.arxiv_2203_13930.evenBinomPoly_eq_prod_quadratic`: factorization of `evenBinomPoly ℂ n`
  into $\prod_{i : \mathrm{Fin}\, n} (X^2 + C(\cot^2\theta_{i+1}))$.
* `Papers.arxiv_2203_13930.esymmEval_cotNodeSq`: identity $\tilde{P}_k(n) = \binom{2n}{2k}$.

## Source correspondence

* Factorization of $f(z) = \sum_{k=0}^n \binom{2n}{2k} z^{2k}$ and root identification
  (`main.tex`, lines 53–55).
* Identity $\tilde{P}_k(n) = \binom{2n}{2k}$ (`main.tex`, line 56).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_13930

open Finset Polynomial

/-- The `l`-th cotangent node angle `(2 * l - 1) / (4 * n) * π` (for `1 ≤ l`). -/
noncomputable def cotNodeAngle (n l : ℕ) : ℝ :=
  (2 * (l : ℝ) - 1) / (4 * (n : ℝ)) * Real.pi

/-- Unfolding formula for `cotNodeAngle`. -/
lemma cotNodeAngle_def (n l : ℕ) :
    cotNodeAngle n l = (2 * (l : ℝ) - 1) / (4 * (n : ℝ)) * Real.pi := by
  rfl

/-- The squared cotangent node `cot²((2 * i + 1) / (4 * n) * π)` indexed by `i : Fin n`. -/
noncomputable def cotNodeSq (n : ℕ) (i : Fin n) : ℝ :=
  Real.cot (cotNodeAngle n (i.1 + 1)) ^ 2

/-- Unfolding formula for `cotNodeSq`. -/
lemma cotNodeSq_def (n : ℕ) (i : Fin n) :
    cotNodeSq n i = Real.cot (cotNodeAngle n (i.1 + 1)) ^ 2 := by
  rfl

/-- The even-degree binomial polynomial `∑ j = 0..n, (2 * n).choose (2 * j) * X ^ (2 * j)`. -/
noncomputable def evenBinomPoly (R : Type*) [Semiring R] (n : ℕ) : R[X] :=
  ∑ j ∈ range (n + 1), C (((2 * n).choose (2 * j) : R)) * X ^ (2 * j)

/-- Identity `2 * f_n(z) = (z + 1) ^ (2 * n) + (z - 1) ^ (2 * n)` for `evenBinomPoly`. -/
theorem two_mul_evenBinomPoly_eval {R : Type*} [CommRing R] (n : ℕ) (z : R) :
    2 * (evenBinomPoly R n).eval z = (z + 1) ^ (2 * n) + (z - 1) ^ (2 * n) := by
  rw [evenBinomPoly, eval_finsetSum, add_pow, sub_eq_add_neg, add_pow]
  simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  rw [← sum_add_distrib]
  have hsplit (g : ℕ → R) :
      (∑ m ∈ range (2 * n + 1), g m) =
        (∑ j ∈ range (n + 1), g (2 * j)) + (∑ j ∈ range n, g (2 * j + 1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega]
      rw [sum_range_succ, sum_range_succ, ih,
        sum_range_succ (fun j => g (2 * j)) (n + 1),
        sum_range_succ (fun j => g (2 * j + 1)) n]
      ring
  rw [hsplit, mul_sum]
  have hodd :
      (∑ j ∈ range n,
        (z ^ (2 * j + 1) * ↑((2 * n).choose (2 * j + 1)) +
          z ^ (2 * j + 1) * (-1 : R) ^ (2 * n - (2 * j + 1)) *
            ↑((2 * n).choose (2 * j + 1)))) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have hjn : j < n := mem_range.mp hj
    have hexp : 2 * n - (2 * j + 1) = 2 * (n - j - 1) + 1 := by omega
    have hpow1 : (-1 : R) ^ (2 * (n - j - 1)) = 1 := by
      rw [pow_mul]
      norm_num
    rw [hexp, pow_add (-1 : R), hpow1]
    ring
  rw [hodd, add_zero]
  refine sum_congr rfl fun j _ => ?_
  have hexp : 2 * n - 2 * j = 2 * (n - j) := by omega
  have hpow1 : (-1 : R) ^ (2 * (n - j)) = 1 := by
    rw [pow_mul]
    norm_num
  rw [hexp, hpow1]
  ring

/-- `evenBinomPoly ℂ n` is monic of degree `2 * n`. -/
lemma evenBinomPoly_monic_and_natDegree (n : ℕ) :
    (evenBinomPoly ℂ n).Monic ∧ (evenBinomPoly ℂ n).natDegree = 2 * n := by
  by_cases hn0 : n = 0
  · subst hn0
    simp [evenBinomPoly]
  rw [evenBinomPoly, sum_range_succ]
  have htop : C (((2 * n).choose (2 * n) : ℂ)) * X ^ (2 * n) = (X : ℂ[X]) ^ (2 * n) := by
    simp
  rw [htop]
  have hmon : (X ^ (2 * n) : ℂ[X]).Monic := monic_X_pow (2 * n)
  have hdeg : (X ^ (2 * n) : ℂ[X]).natDegree = 2 * n := natDegree_X_pow (2 * n)
  have hlt :
      (∑ j ∈ range n, C (((2 * n).choose (2 * j) : ℂ)) * X ^ (2 * j)).natDegree <
        (X ^ (2 * n) : ℂ[X]).natDegree := by
    rw [hdeg]
    refine (natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun j hj => ?_⟩
    have hjn : j < n := mem_range.mp hj
    calc
      (C (((2 * n).choose (2 * j) : ℂ)) * X ^ (2 * j)).natDegree ≤
          (X ^ (2 * j) : ℂ[X]).natDegree := natDegree_C_mul_le _ _
      _ = 2 * j := natDegree_X_pow (2 * j)
      _ < 2 * n := by omega
  refine ⟨?_, ?_⟩
  · rw [add_comm]
    exact hmon.add_of_left (degree_lt_degree hlt)
  · rw [add_comm, natDegree_add_eq_left_of_natDegree_lt hlt, hdeg]

/-- For `1 ≤ n` and `1 ≤ l ≤ 2 * n`, the angle `cotNodeAngle n l` lies strictly in `(0, π)`. -/
lemma cotNodeAngle_pos_and_lt_pi {n l : ℕ} (hn : 1 ≤ n) (hl1 : 1 ≤ l) (hl2 : l ≤ 2 * n) :
    0 < cotNodeAngle n l ∧ cotNodeAngle n l < Real.pi := by
  have hn_pos : (0 : ℝ) < 4 * (n : ℝ) := by positivity
  have hl1' : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl1
  have hl2' : (l : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hl2
  rw [cotNodeAngle]
  refine ⟨?_, ?_⟩
  · exact mul_pos (div_pos (by linarith) hn_pos) Real.pi_pos
  · conv_rhs => rw [← one_mul Real.pi]
    refine mul_lt_mul_of_pos_right ?_ Real.pi_pos
    rw [div_lt_one hn_pos]
    linarith

/-- Each `I * cot (cotNodeAngle n l)` for `1 ≤ l ≤ 2 * n` is a root of `evenBinomPoly ℂ n`. -/
theorem evenBinomPoly_eval_I_mul_cot {n l : ℕ} (hn : 1 ≤ n) (hl1 : 1 ≤ l) (hl2 : l ≤ 2 * n) :
    (evenBinomPoly ℂ n).eval (Complex.I * (Real.cot (cotNodeAngle n l) : ℂ)) = 0 := by
  set θ : ℝ := cotNodeAngle n l
  obtain ⟨hθ0, hθπ⟩ := cotNodeAngle_pos_and_lt_pi hn hl1 hl2
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hsin_ne : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
  set z : ℂ := Complex.I * (Real.cot θ : ℂ)
  have hz_plus :
      (Real.sin θ : ℂ) * (z + 1) = Complex.I * Complex.exp (-Complex.I * (θ : ℂ)) := by
    have hcot : (Real.cot θ : ℂ) = (Real.cos θ : ℂ) / (Real.sin θ : ℂ) := by
      rw [Real.cot_eq_cos_div_sin, Complex.ofReal_div]
    have h1 : (Real.sin θ : ℂ) * (z + 1) =
        Complex.I * ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)) := by
      dsimp [z]
      rw [hcot]
      field_simp [hsin_ne]
      ring_nf
      simp [Complex.I_sq]
    have h2 : Complex.exp (-Complex.I * (θ : ℂ)) =
        (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
      have hexp := Complex.exp_mul_I (-(θ : ℂ))
      rw [show -(θ : ℂ) * Complex.I = -Complex.I * (θ : ℂ) by ring,
        Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hexp
      rw [hexp]
      ring
    rw [h1, h2]
  have hz_minus :
      (Real.sin θ : ℂ) * (z - 1) = Complex.I * Complex.exp (Complex.I * (θ : ℂ)) := by
    have hcot : (Real.cot θ : ℂ) = (Real.cos θ : ℂ) / (Real.sin θ : ℂ) := by
      rw [Real.cot_eq_cos_div_sin, Complex.ofReal_div]
    have h1 : (Real.sin θ : ℂ) * (z - 1) =
        Complex.I * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) := by
      dsimp [z]
      rw [hcot]
      field_simp [hsin_ne]
      ring_nf
      simp only [Complex.I_sq]
      ring
    have h2 : Complex.exp (Complex.I * (θ : ℂ)) =
        (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
      have hexp := Complex.exp_mul_I (θ : ℂ)
      rw [show (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) by ring,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hexp
      rw [hexp]
      ring
    rw [h1, h2]
  have hcos_zero : Real.cos ((2 * (n : ℝ)) * θ) = 0 := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : 2 * (n : ℝ) * θ = ((l - 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by
      rw [Nat.cast_sub hl1, Nat.cast_one]
      dsimp [θ, cotNodeAngle]
      field_simp [hn_ne]
      ring
    rw [harg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  have hsum_zero : (z + 1) ^ (2 * n) + (z - 1) ^ (2 * n) = 0 := by
    have hmul :
        (Real.sin θ : ℂ) ^ (2 * n) * ((z + 1) ^ (2 * n) + (z - 1) ^ (2 * n)) = 0 := by
      calc
        (Real.sin θ : ℂ) ^ (2 * n) * ((z + 1) ^ (2 * n) + (z - 1) ^ (2 * n)) =
            ((Real.sin θ : ℂ) * (z + 1)) ^ (2 * n) + ((Real.sin θ : ℂ) * (z - 1)) ^ (2 * n) := by
          rw [mul_add, ← mul_pow, ← mul_pow]
        _ = (Complex.I * Complex.exp (-Complex.I * (θ : ℂ))) ^ (2 * n) +
              (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * n) := by
          rw [hz_plus, hz_minus]
        _ = Complex.I ^ (2 * n) *
              (Complex.exp (-(2 * (n : ℂ) * (θ : ℂ)) * Complex.I) +
                Complex.exp ((2 * (n : ℂ) * (θ : ℂ)) * Complex.I)) := by
          rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
          push_cast
          ring_nf
        _ = Complex.I ^ (2 * n) * (2 * (Real.cos ((2 * (n : ℝ)) * θ) : ℂ)) := by
          rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
            Complex.ofReal_cos]
          push_cast
          ring
        _ = 0 := by simp [hcos_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hsin_ne)
  have heval := two_mul_evenBinomPoly_eval n z
  rw [hsum_zero] at heval
  exact (mul_eq_zero.mp heval).resolve_left two_ne_zero

/-- The `2 * n` roots `I * cot (cotNodeAngle n l)` for `l ∈ Icc 1 (2 * n)` are pairwise distinct. -/
lemma cotNode_injOn {n : ℕ} (hn : 1 ≤ n) :
    Set.InjOn (fun l : ℕ => Complex.I * (Real.cot (cotNodeAngle n l) : ℂ)) (Icc 1 (2 * n)) := by
  intro l₁ hl₁ l₂ hl₂ heq
  rw [mem_coe, mem_Icc] at hl₁ hl₂
  have hcot_eq : Real.cot (cotNodeAngle n l₁) = Real.cot (cotNodeAngle n l₂) := by
    apply Complex.ofReal_injective
    exact mul_left_cancel₀ Complex.I_ne_zero heq
  obtain ⟨h1_0, h1_π⟩ := cotNodeAngle_pos_and_lt_pi hn hl₁.1 hl₁.2
  obtain ⟨h2_0, h2_π⟩ := cotNodeAngle_pos_and_lt_pi hn hl₂.1 hl₂.2
  have hs1 : 0 < Real.sin (cotNodeAngle n l₁) := Real.sin_pos_of_pos_of_lt_pi h1_0 h1_π
  have hs2 : 0 < Real.sin (cotNodeAngle n l₂) := Real.sin_pos_of_pos_of_lt_pi h2_0 h2_π
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_eq_div_iff hs1.ne' hs2.ne'] at hcot_eq
  have hsin_sub : Real.sin (cotNodeAngle n l₂ - cotNodeAngle n l₁) = 0 := by
    rw [Real.sin_sub]
    linarith
  have hang_eq : cotNodeAngle n l₁ = cotNodeAngle n l₂ := by
    rcases lt_trichotomy (cotNodeAngle n l₁) (cotNodeAngle n l₂) with hlt | heq' | hgt
    · exfalso
      have hpos : 0 < Real.sin (cotNodeAngle n l₂ - cotNodeAngle n l₁) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith
    · exact heq'
    · exfalso
      have hpos : 0 < Real.sin (cotNodeAngle n l₁ - cotNodeAngle n l₂) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [← neg_sub (cotNodeAngle n l₂), Real.sin_neg] at hpos
      linarith
  have hn_pos : (0 : ℝ) < 4 * (n : ℝ) := by positivity
  dsimp [cotNodeAngle] at hang_eq
  have hl_cast : (l₁ : ℝ) = (l₂ : ℝ) := by
    have h1 := mul_right_cancel₀ Real.pi_ne_zero hang_eq
    rw [div_eq_div_iff hn_pos.ne' hn_pos.ne'] at h1
    have h2 := mul_right_cancel₀ hn_pos.ne' h1
    linarith
  exact Nat.cast_injective hl_cast

private lemma isCoprime_X_sub_C_of_ne {a b : ℂ} (hab : a ≠ b) :
    IsCoprime (X - C a) (X - C b) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨C ((b - a)⁻¹), -C ((b - a)⁻¹), ?_⟩
  have h1 : C ((b - a)⁻¹) * (X - C a) + -C ((b - a)⁻¹) * (X - C b) =
      C ((b - a)⁻¹ * (b - a)) := by
    rw [map_mul, map_sub]
    ring
  rw [h1, inv_mul_cancel₀ hba, map_one]

/-- Linear factorization of `evenBinomPoly ℂ n` into `∏ l ∈ Icc 1 (2 * n), (X - C z_l)`. -/
theorem evenBinomPoly_eq_prod_linear {n : ℕ} (hn : 1 ≤ n) :
    evenBinomPoly ℂ n =
      ∏ l ∈ Icc 1 (2 * n), (X - C (Complex.I * (Real.cot (cotNodeAngle n l) : ℂ))) := by
  let S := Icc 1 (2 * n)
  let r (l : ℕ) : ℂ := Complex.I * (Real.cot (cotNodeAngle n l) : ℂ)
  let q : ℂ[X] := ∏ l ∈ S, (X - C (r l))
  have hq_monic : q.Monic := monic_prod_of_monic S _ fun _ _ => monic_X_sub_C _
  have hq_deg : q.natDegree = 2 * n := by
    rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp [S, Nat.card_Icc]
  have hdvd : q ∣ evenBinomPoly ℂ n := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro l₁ hl₁ l₂ hl₂ hne
      exact isCoprime_X_sub_C_of_ne (fun h => hne (cotNode_injOn hn hl₁ hl₂ h))
    · intro l hl
      rw [mem_Icc] at hl
      rw [dvd_iff_isRoot, IsRoot]
      exact evenBinomPoly_eval_I_mul_cot hn hl.1 hl.2
  obtain ⟨hf_monic, hf_deg⟩ := evenBinomPoly_monic_and_natDegree n
  exact eq_of_monic_of_dvd_of_natDegree_le hq_monic hf_monic hdvd (by rw [hq_deg, hf_deg])

/-- Quadratic factorization of `evenBinomPoly ℂ n`:
`∑ j = 0..n, (2 * n).choose (2 * j) * X ^ (2 * j) = ∏ i : Fin n, (X ^ 2 + C (cotNodeSq n i))`. -/
theorem evenBinomPoly_eq_prod_quadratic {n : ℕ} (hn : 1 ≤ n) :
    evenBinomPoly ℂ n = ∏ i : Fin n, (X ^ 2 + C ((cotNodeSq n i : ℂ))) := by
  rw [evenBinomPoly_eq_prod_linear hn]
  have hunion : Icc 1 (2 * n) = Icc 1 n ∪ Icc (n + 1) (2 * n) := by
    ext l
    simp only [mem_Icc, mem_union]
    omega
  have hdisj : Disjoint (Icc 1 n) (Icc (n + 1) (2 * n)) := by
    rw [Finset.disjoint_left]
    intro l hl₁ hl₂
    rw [mem_Icc] at hl₁ hl₂
    omega
  rw [hunion, prod_union hdisj]
  have hpair :
      (∏ l ∈ Icc (n + 1) (2 * n), (X - C (Complex.I * (Real.cot (cotNodeAngle n l) : ℂ)))) =
        ∏ l ∈ Icc 1 n, (X + C (Complex.I * (Real.cot (cotNodeAngle n l) : ℂ))) := by
    refine prod_bij (fun l _ => 2 * n + 1 - l) ?_ ?_ ?_ ?_
    · intro l hl
      rw [mem_Icc] at hl ⊢
      omega
    · intro l₁ hl₁ l₂ hl₂ heq
      rw [mem_Icc] at hl₁ hl₂
      omega
    · intro m hm
      rw [mem_Icc] at hm
      refine ⟨2 * n + 1 - m, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro l hl
      rw [mem_Icc] at hl
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hang : cotNodeAngle n (2 * n + 1 - l) = Real.pi - cotNodeAngle n l := by
        dsimp [cotNodeAngle]
        rw [Nat.cast_sub (by omega : l ≤ 2 * n + 1)]
        push_cast
        field_simp [hn_ne]
        ring
      have hcot_pi : Real.cot (Real.pi - cotNodeAngle n l) = -Real.cot (cotNodeAngle n l) := by
        rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub,
          neg_div]
      rw [hang, hcot_pi, Complex.ofReal_neg, mul_neg, map_neg, sub_eq_add_neg]
  rw [hpair, ← prod_mul_distrib]
  have hquad :
      (∏ l ∈ Icc 1 n,
        ((X - C (Complex.I * (Real.cot (cotNodeAngle n l) : ℂ))) *
          (X + C (Complex.I * (Real.cot (cotNodeAngle n l) : ℂ))))) =
        ∏ l ∈ Icc 1 n, (X ^ 2 + C ((Real.cot (cotNodeAngle n l) ^ 2 : ℝ) : ℂ)) := by
    refine prod_congr rfl fun l _ => ?_
    have hsq : (Complex.I * (Real.cot (cotNodeAngle n l) : ℂ)) ^ 2 =
        -((Real.cot (cotNodeAngle n l) ^ 2 : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq]
      push_cast
      ring
    calc
      (X - C (Complex.I * (Real.cot (cotNodeAngle n l) : ℂ))) *
          (X + C (Complex.I * (Real.cot (cotNodeAngle n l) : ℂ))) =
          X ^ 2 - C ((Complex.I * (Real.cot (cotNodeAngle n l) : ℂ)) ^ 2) := by
        rw [map_pow]
        ring
      _ = X ^ 2 + C ((Real.cot (cotNodeAngle n l) ^ 2 : ℝ) : ℂ) := by
        rw [hsq, map_neg, sub_neg_eq_add]
  rw [hquad]
  refine prod_bij (fun l hl => ⟨l - 1, by have := mem_Icc.mp hl; omega⟩) ?_ ?_ ?_ ?_
  · intro _ _
    exact mem_univ _
  · intro l₁ hl₁ l₂ hl₂ heq
    rw [mem_Icc] at hl₁ hl₂
    have hval := congrArg Fin.val heq
    dsimp at hval
    omega
  · intro i _
    refine ⟨i.1 + 1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    ext
    simp
  · intro l hl
    rw [mem_Icc] at hl
    have hsub : l - 1 + 1 = l := Nat.sub_add_cancel hl.1
    simp [cotNodeSq, hsub]

private lemma coeff_comp_X_sq_two_mul {R : Type*} [Semiring R] (p : R[X]) (m : ℕ) :
    (p.comp (X ^ 2)).coeff (2 * m) = p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp [add_comp, ihp, ihq]
  | monomial k c =>
    rw [monomial_comp, ← pow_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases hkm : k = m
    · subst hkm
      simp
    · have h2 : 2 * k ≠ 2 * m := by omega
      simp [Ne.symm hkm]

/-- The `k`-th elementary symmetric polynomial of `cot²((2 * l - 1) / (4 * n) * π)` for
`l = 1, ..., n` equals `(2 * n).choose (2 * k)` (for `1 ≤ n`). -/
theorem esymmEval_cotNodeSq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    esymmEval (cotNodeSq n) k = ((2 * n).choose (2 * k) : ℝ) := by
  by_cases hk : k ≤ n
  · apply Complex.ofReal_injective
    have hesymm_cast :
        ((esymmEval (cotNodeSq n) k : ℝ) : ℂ) = esymmEval (fun i => (cotNodeSq n i : ℂ)) k := by
      simp [esymmEval_def]
    rw [hesymm_cast, esymmEval_eq_prod_X_add_C_coeff _ hk]
    have hcomp :
        (∏ i : Fin n, (X ^ 2 + C ((cotNodeSq n i : ℂ)))) =
          (∏ i : Fin n, (X + C ((cotNodeSq n i : ℂ)))).comp (X ^ 2) := by
      rw [Polynomial.prod_comp]
      refine prod_congr rfl fun i _ => ?_
      simp [add_comp, C_comp]
    have hcoeff :=
      congrArg (fun p : ℂ[X] => p.coeff (2 * (n - k))) (evenBinomPoly_eq_prod_quadratic hn)
    rw [hcomp, coeff_comp_X_sq_two_mul] at hcoeff
    rw [← hcoeff, evenBinomPoly, finsetSum_coeff]
    rw [sum_eq_single (n - k)]
    · simp only [coeff_C_mul_X_pow, ↓reduceIte]
      have hchoose : (2 * n).choose (2 * (n - k)) = (2 * n).choose (2 * k) := by
        rw [← Nat.choose_symm (by omega : 2 * k ≤ 2 * n),
          show 2 * n - 2 * k = 2 * (n - k) by omega]
      rw [hchoose]
      push_cast
      rfl
    · intro j _ hj
      rw [coeff_C_mul_X_pow]
      have h2 : 2 * (n - k) ≠ 2 * j := by omega
      simp [h2]
    · intro hmem
      exfalso
      apply hmem
      rw [mem_range]
      omega
  · push Not at hk
    rw [esymmEval_of_gt _ hk]
    simp [Nat.choose_eq_zero_of_lt (by omega : 2 * n < 2 * k)]

end Papers.arxiv_2203_13930
