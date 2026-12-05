module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanxiong Zhang, "Irreducibility of
   Chebyshev-Lissajous polynomials", arXiv:2204.00083 (v1), https://arxiv.org/abs/2204.00083.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2204_00083.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Papers.arxiv_2204_00083.CoprimeIrreducibility
import Papers.arxiv_2204_00083.Factorization

/-!
# Curve Decomposition of Non-Degenerate and Degenerate Chebyshev-Lissajous Zero Loci

This module establishes the Bézout cosine parameterization of coprime Chebyshev-Lissajous zero loci,
proves Merino's curve-decomposition conjecture for non-degenerate Chebyshev-Lissajous polynomials on
all of $\mathbb{R}^2$, and formalizes the degenerate polynomial factorizations and curve-union
theorems for $T_n(x) \mp T_m(y) = 0$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_00083.realZeroLocus_chebyshevLissajous_eq_lissajousCurve` and
  `Papers.arxiv_2204_00083.realZeroLocus_chebyshevLissajous_eq_lissajousCurve_of_coprime`:
  equality between the unrestricted real zero locus of a coprime non-degenerate Chebyshev-Lissajous
  polynomial and a single parametric Lissajous curve.
* `Papers.arxiv_2204_00083.realZeroLocus_T_sub_T_inter_Icc_eq_lissajousCurve` and
  `Papers.arxiv_2204_00083.realZeroLocus_T_add_T_inter_Icc_eq_lissajousCurve`: equality on
  $[-1, 1] \times [-1, 1]$ between the zero locus of $T_n(x) \mp T_m(y)$ for coprime positive
  frequencies and a single degenerate Lissajous curve.
* `Papers.arxiv_2204_00083.chebyshevLissajous_eq_prod_gcd` and
  `Papers.arxiv_2204_00083.irreducible_factor_chebyshevLissajous_gcd`: factorization of
  `chebyshevLissajous n m δ` into $d = \gcd(m, n)$ coprime Chebyshev-Lissajous factors, each
  irreducible over $\mathbb{C}$ when $\sin\delta \neq 0$.
* `Papers.arxiv_2204_00083.realZeroLocus_chebyshevLissajous_eq_biUnion` and
  `Papers.arxiv_2204_00083.exists_finset_isLissajousCurve_realZeroLocus_chebyshevLissajous`:
  decomposition of the real zero locus of `chebyshevLissajous n m δ` ($\sin\delta \neq 0$) into
  $d = \gcd(m, n)$ Lissajous curves.
* `Papers.arxiv_2204_00083.T_sub_T_eq_prod_of_gcd_odd`,
  `Papers.arxiv_2204_00083.T_add_T_eq_prod_of_gcd_odd`,
  `Papers.arxiv_2204_00083.T_add_T_eq_prod_of_gcd_even`,
  `Papers.arxiv_2204_00083.T_two_mul_add_T_two_mul`,
  `Papers.arxiv_2204_00083.T_two_mul_sub_T_two_mul`,
  `Papers.arxiv_2204_00083.exists_prod_irreducible_complex_T_sub_T`, and
  `Papers.arxiv_2204_00083.exists_prod_irreducible_complex_T_add_T`: explicit parity-dependent
  factorizations and complete factorizations of $T_n(x) \mp T_m(y)$ into $\mathbb{C}$-irreducible
  factors.
* `Papers.arxiv_2204_00083.exists_finset_isLissajousCurve_realZeroLocus_T_sub_T_inter_Icc` and
  `Papers.arxiv_2204_00083.exists_finset_isLissajousCurve_realZeroLocus_T_add_T_inter_Icc`:
  decomposition of the $[-1, 1] \times [-1, 1]$ zero locus of $T_n(x) \mp T_m(y)$ into finitely
  many Lissajous curves for all positive integers $m, n$.
* `Papers.arxiv_2204_00083.not_exists_finset_isLissajousCurve_realZeroLocus_T_sub_T`,
  `Papers.arxiv_2204_00083.two_two_mem_realZeroLocus_T_one_sub_T_one`,
  `Papers.arxiv_2204_00083.two_neg_two_mem_realZeroLocus_T_one_add_T_one`, and
  `Papers.arxiv_2204_00083.exists_finset_isLissajousCurve_realZeroLocus_T_add_T_iff`:
  unbounded hyperbolic points outside $[-1, 1]^2$ and exact parity characterization on unrestricted
  $\mathbb{R}^2$.

## Source correspondence

* Hanxiong Zhang, *Irreducibility of Chebyshev-Lissajous polynomials*, `arXiv:2204.00083v1`:
  * Section 1, Conjecture 1 (, lines 116–119) and Section 7 (lines 330–341) ->
    `chebyshevLissajous_eq_prod_gcd`, `irreducible_factor_chebyshevLissajous_gcd`,
    `realZeroLocus_chebyshevLissajous_eq_biUnion`,
    `exists_finset_isLissajousCurve_realZeroLocus_chebyshevLissajous`.
  * Section 9 (lines 376–409) -> `T_sub_T_eq_prod_of_gcd_odd`, `T_add_T_eq_prod_of_gcd_odd`,
    `T_add_T_eq_prod_of_gcd_even`, `T_two_mul_add_T_two_mul`, `T_two_mul_sub_T_two_mul`,
    `exists_prod_irreducible_complex_T_sub_T`, `exists_prod_irreducible_complex_T_add_T`,
    `exists_finset_isLissajousCurve_realZeroLocus_T_sub_T_inter_Icc`,
    `exists_finset_isLissajousCurve_realZeroLocus_T_add_T_inter_Icc`.

## Formalization Notes

* Under Section 1's parametric definition $x = \cos(mt + a)$, $y = \cos(nt + b)$ ($t \in
  \mathbb{R}$), every Lissajous curve is contained in $[-1, 1] \times [-1, 1]$. In the
  non-degenerate case $\sin\delta \neq 0$ (Section 7), completing the square forces the entire real
  zero locus in $\mathbb{R}^2$ to lie in $[-1, 1] \times [-1, 1]$, so Conjecture 1 holds on all of
  $\mathbb{R}^2$ as stated. In the degenerate case $T_n(x) \pm T_m(y) = 0$ (`arXiv:2204.00083v1`,
  Section 9, lines 379–381), the unrestricted real zero locus in $\mathbb{R}^2$ has unbounded
  branches outside $[-1, 1] \times [-1, 1]$ for $T_n(x) - T_m(y) = 0$ for all positive integers
  $m, n$ (for instance $(\cosh m, \cosh n)$, and concretely $(2, 2)$ when $m = n = 1$) and for
  $T_n(x) + T_m(y) = 0$ whenever $m$ or $n$ is odd (concretely $(2, -2)$ when $m = n = 1$); on
  unrestricted $\mathbb{R}^2$, the zero locus of $T_n(x) + T_m(y) = 0$ is a finite union of
  Lissajous curves if and only if both $m$ and $n$ are even
  (`exists_finset_isLissajousCurve_realZeroLocus_T_add_T_iff`). Restricting the degenerate locus to
  $[-1, 1] \times [-1, 1]$ yields a finite union of Lissajous curves for all positive integers
  $m, n$, and all polynomial factorizations into $\mathbb{C}$-irreducible factors in Section 9 hold
  for all positive integers $m, n$.
-/

public section

namespace Papers.arxiv_2204_00083

/-! ### Bézout parametric characterization of single coprime zero loci -/

private theorem cos_add_int_mul_two_pi (θ : ℝ) (z : ℤ) :
    Real.cos (θ + 2 * (z : ℝ) * Real.pi) = Real.cos θ := by
  have harg : θ + 2 * (z : ℝ) * Real.pi = θ + ((2 * z : ℤ) : ℝ) * Real.pi := by
    push_cast
    ring
  rw [harg, Real.cos_add_int_mul_pi]
  have hpow : (-1 : ℝ) ^ (2 * z) = 1 := by
    rw [zpow_mul]
    norm_num
  rw [hpow, one_mul]

private theorem cos_eq_cos_imp {u v : ℝ} (h : Real.cos u = Real.cos v) :
    ∃ k : ℤ, u = v + 2 * k * Real.pi ∨ u = -v + 2 * k * Real.pi := by
  have hsub : Real.cos u - Real.cos v = 0 := sub_eq_zero.mpr h
  rw [Real.cos_sub_cos] at hsub
  have hor : Real.sin ((u + v) / 2) = 0 ∨ Real.sin ((u - v) / 2) = 0 := by
    rcases mul_eq_zero.mp hsub with hleft | hright
    · exact Or.inl ((mul_eq_zero.mp hleft).resolve_left (by norm_num))
    · exact Or.inr hright
  rcases hor with hplus | hminus
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hplus
    exact ⟨k, Or.inr (by linarith)⟩
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hminus
    exact ⟨k, Or.inl (by linarith)⟩

private theorem bezout_cos_mem_lissajousCurve {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : m.Coprime n) {a b α β : ℝ}
    (hcos :
      Real.cos (n * α - m * β) = Real.cos (m * b - n * a) ∨
        Real.cos (n * α + m * β) = Real.cos (m * b - n * a)) :
    (Real.cos α, Real.cos β) ∈ lissajousCurve m n a b := by
  have hred :
      ∃ α₀ β₀ : ℝ,
        Real.cos α₀ = Real.cos α ∧
          Real.cos β₀ = Real.cos β ∧
          Real.cos (m * β₀ - n * α₀) = Real.cos (m * b - n * a) := by
    rcases hcos with hsub | hadd
    · refine ⟨α, β, rfl, rfl, ?_⟩
      have hneg : (m : ℝ) * β - (n : ℝ) * α = -((n : ℝ) * α - (m : ℝ) * β) := by ring
      rw [hneg, Real.cos_neg, hsub]
    · refine ⟨α, -β, rfl, Real.cos_neg β, ?_⟩
      have hneg : (m : ℝ) * (-β) - (n : ℝ) * α = -((n : ℝ) * α + (m : ℝ) * β) := by ring
      rw [hneg, Real.cos_neg, hadd]
  obtain ⟨α₀, β₀, hα₀, hβ₀, hcos₀⟩ := hred
  have hlin :
      ∃ (α₁ β₁ : ℝ) (k : ℤ),
        Real.cos α₁ = Real.cos α ∧
          Real.cos β₁ = Real.cos β ∧
          (m : ℝ) * β₁ - (n : ℝ) * α₁ = ((m : ℝ) * b - (n : ℝ) * a) + 2 * k * Real.pi := by
    obtain ⟨k₀, hk₀ | hk₀⟩ := cos_eq_cos_imp hcos₀
    · exact ⟨α₀, β₀, k₀, hα₀, hβ₀, hk₀⟩
    · refine ⟨-α₀, -β₀, -k₀, (Real.cos_neg α₀).trans hα₀, (Real.cos_neg β₀).trans hβ₀, ?_⟩
      push_cast
      linarith
  obtain ⟨α₁, β₁, k, hα₁, hβ₁, hk⟩ := hlin
  have hbz_int : (m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n = 1 := by
    have hgcd := Nat.gcd_eq_gcd_ab m n
    rw [hcop.gcd_eq_one] at hgcd
    exact_mod_cast hgcd.symm
  have hbz_real : (m : ℝ) * (m.gcdA n : ℝ) + (n : ℝ) * (m.gcdB n : ℝ) = 1 := by
    exact_mod_cast hbz_int
  let u_z : ℤ := -k * m.gcdA n
  let v_z : ℤ := k * m.gcdB n
  let α' : ℝ := α₁ + 2 * (v_z : ℝ) * Real.pi
  let β' : ℝ := β₁ + 2 * (u_z : ℝ) * Real.pi
  have hα' : Real.cos α' = Real.cos α := (cos_add_int_mul_two_pi α₁ v_z).trans hα₁
  have hβ' : Real.cos β' = Real.cos β := (cos_add_int_mul_two_pi β₁ u_z).trans hβ₁
  have huv : (m : ℝ) * (u_z : ℝ) - (n : ℝ) * (v_z : ℝ) = -(k : ℝ) := by
    dsimp [u_z, v_z]
    push_cast
    linear_combination -(k : ℝ) * hbz_real
  have hcross : (α' - a) * (n : ℝ) = (β' - b) * (m : ℝ) := by
    dsimp [α', β']
    linear_combination -hk - 2 * Real.pi * huv
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have ht_eq : (α' - a) / (m : ℝ) = (β' - b) / (n : ℝ) :=
    (div_eq_div_iff hm_ne hn_ne).mpr hcross
  let t : ℝ := (α' - a) / (m : ℝ)
  rw [mem_lissajousCurve_iff]
  refine ⟨t, ?_, ?_⟩
  · have hmt : (m : ℝ) * t + a = α' := by
      dsimp [t]
      rw [mul_div_cancel₀ _ hm_ne, sub_add_cancel]
    rw [hmt, hα']
  · have hnt : (n : ℝ) * t + b = β' := by
      change (n : ℝ) * ((α' - a) / (m : ℝ)) + b = β'
      rw [ht_eq, mul_div_cancel₀ _ hn_ne, sub_add_cancel]
    rw [hnt, hβ']

private theorem eval_aeval_X (p : Polynomial ℝ) (i : Fin 2) (v : Fin 2 → ℝ) :
    MvPolynomial.eval v (p.aeval (MvPolynomial.X i)) = p.eval (v i) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial k a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

private theorem aeval_aeval_X (p : Polynomial ℝ) (i : Fin 2)
    (w : Fin 2 → MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.aeval w : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ)
        (p.aeval (MvPolynomial.X i)) =
      p.aeval (w i) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow, AlgHom.commutes,
      MvPolynomial.aeval_X]

/-- For coprime positive integers `m` and `n` and real phases `a` and `b` with
$\sin(mb - na) \neq 0$, the unrestricted real zero locus of
`chebyshevLissajous n m (m * b - n * a)` equals `lissajousCurve m n a b`. -/
theorem realZeroLocus_chebyshevLissajous_eq_lissajousCurve {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : m.Coprime n) {a b : ℝ} (hsin : Real.sin (m * b - n * a) ≠ 0) :
    realZeroLocus (chebyshevLissajous n m (m * b - n * a)) = lissajousCurve m n a b := by
  refine Set.Subset.antisymm ?_ (lissajousCurve_subset_realZeroLocus_chebyshevLissajous m n a b)
  rintro ⟨x, y⟩ hxy
  obtain ⟨hx_mem, hy_mem⟩ := realZeroLocus_chebyshevLissajous_subset_Icc_prod hn hm hsin hxy
  let α : ℝ := Real.arccos x
  let β : ℝ := Real.arccos y
  have hx : Real.cos α = x := Real.cos_arccos hx_mem.1 hx_mem.2
  have hy : Real.cos β = y := Real.cos_arccos hy_mem.1 hy_mem.2
  rw [mem_realZeroLocus_iff, eval_chebyshevLissajous] at hxy
  dsimp only at hxy
  rw [← hx, ← hy, Polynomial.Chebyshev.T_real_cos, Polynomial.Chebyshev.T_real_cos] at hxy
  simp only [Int.cast_natCast] at hxy
  rw [cos_sq_sub_two_cos_mul_add_cos_sq_sub_sin_sq] at hxy
  have hbranch :
      Real.cos ((n : ℝ) * α - (m : ℝ) * β) = Real.cos ((m : ℝ) * b - (n : ℝ) * a) ∨
        Real.cos ((n : ℝ) * α + (m : ℝ) * β) = Real.cos ((m : ℝ) * b - (n : ℝ) * a) := by
    rcases mul_eq_zero.mp hxy with hadd | hsub
    · exact Or.inr (sub_eq_zero.mp hadd)
    · exact Or.inl (sub_eq_zero.mp hsub)
  rw [← hx, ← hy]
  exact bezout_cos_mem_lissajousCurve hm hn hcop hbranch

/-- For coprime positive integers `m` and `n` and any real phase `δ` with $\sin\delta \neq 0$,
the unrestricted real zero locus of `chebyshevLissajous n m δ` equals
`lissajousCurve m n 0 (δ / m)`. -/
theorem realZeroLocus_chebyshevLissajous_eq_lissajousCurve_of_coprime {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (hcop : m.Coprime n) {δ : ℝ} (hsin : Real.sin δ ≠ 0) :
    realZeroLocus (chebyshevLissajous n m δ) = lissajousCurve m n 0 (δ / m) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hδ : (m : ℝ) * (δ / m) - (n : ℝ) * 0 = δ := by
    rw [mul_zero, sub_zero, mul_div_cancel₀ _ hm_ne]
  have hsin' : Real.sin ((m : ℝ) * (δ / m) - (n : ℝ) * 0) ≠ 0 := by rwa [hδ]
  conv_lhs => rw [← hδ]
  exact realZeroLocus_chebyshevLissajous_eq_lissajousCurve hm hn hcop hsin'

/-- For coprime positive integers `m` and `n`, the intersection of the real zero locus of
$T_n(x) - T_m(y)$ with $[-1, 1] \times [-1, 1]$ equals `lissajousCurve m n 0 0`. -/
theorem realZeroLocus_T_sub_T_inter_Icc_eq_lissajousCurve {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : m.Coprime n) :
    realZeroLocus
        ((Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) -
          (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1)) ∩
      (Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1) =
    lissajousCurve m n 0 0 := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro ⟨x, y⟩ ⟨hxy, hx_mem, hy_mem⟩
    let α : ℝ := Real.arccos x
    let β : ℝ := Real.arccos y
    have hx : Real.cos α = x := Real.cos_arccos hx_mem.1 hx_mem.2
    have hy : Real.cos β = y := Real.cos_arccos hy_mem.1 hy_mem.2
    rw [mem_realZeroLocus_iff, map_sub, eval_aeval_X, eval_aeval_X] at hxy
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hxy
    rw [← hx, ← hy, Polynomial.Chebyshev.T_real_cos, Polynomial.Chebyshev.T_real_cos] at hxy
    simp only [Int.cast_natCast] at hxy
    obtain ⟨k, hk | hk⟩ := cos_eq_cos_imp (sub_eq_zero.mp hxy)
    · rw [← hx, ← hy]
      refine bezout_cos_mem_lissajousCurve hm hn hcop (Or.inl ?_)
      have harg : (n : ℝ) * α - (m : ℝ) * β = 0 + 2 * (k : ℝ) * Real.pi := by linarith
      rw [harg, cos_add_int_mul_two_pi, mul_zero, mul_zero, sub_self]
    · rw [← hx, ← hy]
      refine bezout_cos_mem_lissajousCurve hm hn hcop (Or.inr ?_)
      have harg : (n : ℝ) * α + (m : ℝ) * β = 0 + 2 * (k : ℝ) * Real.pi := by linarith
      rw [harg, cos_add_int_mul_two_pi, mul_zero, mul_zero, sub_self]
  · intro p hp
    refine ⟨?_, lissajousCurve_subset_Icc_prod m n 0 0 hp⟩
    obtain ⟨t, hx, hy⟩ := mem_lissajousCurve_iff.mp hp
    rw [mem_realZeroLocus_iff, map_sub, eval_aeval_X, eval_aeval_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hx, hy, Polynomial.Chebyshev.T_real_cos, Polynomial.Chebyshev.T_real_cos]
    simp only [Int.cast_natCast, add_zero]
    have hmul : (n : ℝ) * ((m : ℝ) * t) = (m : ℝ) * ((n : ℝ) * t) := by ring
    rw [hmul, sub_self]

/-- For coprime positive integers `m` and `n`, the intersection of the real zero locus of
$T_n(x) + T_m(y)$ with $[-1, 1] \times [-1, 1]$ equals `lissajousCurve m n 0 (π / m)`. -/
theorem realZeroLocus_T_add_T_inter_Icc_eq_lissajousCurve {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : m.Coprime n) :
    realZeroLocus
        ((Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) +
          (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1)) ∩
      (Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1) =
    lissajousCurve m n 0 (Real.pi / m) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hphase : (m : ℝ) * (Real.pi / m) - (n : ℝ) * 0 = Real.pi := by
    rw [mul_zero, sub_zero, mul_div_cancel₀ _ hm_ne]
  refine Set.Subset.antisymm ?_ ?_
  · rintro ⟨x, y⟩ ⟨hxy, hx_mem, hy_mem⟩
    let α : ℝ := Real.arccos x
    let β : ℝ := Real.arccos y
    have hx : Real.cos α = x := Real.cos_arccos hx_mem.1 hx_mem.2
    have hy : Real.cos β = y := Real.cos_arccos hy_mem.1 hy_mem.2
    rw [mem_realZeroLocus_iff, map_add, eval_aeval_X, eval_aeval_X] at hxy
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hxy
    rw [← hx, ← hy, Polynomial.Chebyshev.T_real_cos, Polynomial.Chebyshev.T_real_cos] at hxy
    simp only [Int.cast_natCast] at hxy
    have hcos_eq : Real.cos ((n : ℝ) * α) = Real.cos ((m : ℝ) * β + Real.pi) := by
      rw [Real.cos_add_pi]
      linarith
    obtain ⟨k, hk | hk⟩ := cos_eq_cos_imp hcos_eq
    · rw [← hx, ← hy]
      refine bezout_cos_mem_lissajousCurve hm hn hcop (Or.inl ?_)
      have harg : (n : ℝ) * α - (m : ℝ) * β = Real.pi + 2 * (k : ℝ) * Real.pi := by linarith
      rw [harg, cos_add_int_mul_two_pi, hphase]
    · rw [← hx, ← hy]
      refine bezout_cos_mem_lissajousCurve hm hn hcop (Or.inr ?_)
      have harg : (n : ℝ) * α + (m : ℝ) * β = -Real.pi + 2 * (k : ℝ) * Real.pi := by linarith
      rw [harg, cos_add_int_mul_two_pi, Real.cos_neg, hphase]
  · intro p hp
    refine ⟨?_, lissajousCurve_subset_Icc_prod m n 0 (Real.pi / m) hp⟩
    obtain ⟨t, hx, hy⟩ := mem_lissajousCurve_iff.mp hp
    rw [mem_realZeroLocus_iff, map_add, eval_aeval_X, eval_aeval_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hx, hy, Polynomial.Chebyshev.T_real_cos, Polynomial.Chebyshev.T_real_cos]
    simp only [Int.cast_natCast, add_zero]
    have harg : (m : ℝ) * ((n : ℝ) * t + Real.pi / m) = (n : ℝ) * ((m : ℝ) * t) + Real.pi := by
      calc
        (m : ℝ) * ((n : ℝ) * t + Real.pi / m) =
            (n : ℝ) * ((m : ℝ) * t) + (m : ℝ) * (Real.pi / m) := by ring
        _ = (n : ℝ) * ((m : ℝ) * t) + Real.pi := by rw [mul_div_cancel₀ _ hm_ne]
    rw [harg, Real.cos_add_pi, add_neg_cancel]

/-! ### Non-degenerate `gcd` factorization and finite union of Lissajous curves -/

/-- Decomposition of `chebyshevLissajous n m δ` into $4^{d - 1}$ times the product of
$d = \gcd(m, n)$ coprime Chebyshev-Lissajous factors for any positive integer `m`, natural number
`n`, and real phase `δ`. -/
theorem chebyshevLissajous_eq_prod_gcd {m n : ℕ} (hm : 0 < m) (δ : ℝ) :
    chebyshevLissajous n m δ =
      MvPolynomial.C (4 ^ (Nat.gcd m n - 1) : ℝ) *
        ∏ k ∈ Finset.Icc 1 (Nat.gcd m n),
          chebyshevLissajous (n / Nat.gcd m n) (m / Nat.gcd m n)
            ((δ + 2 * k * Real.pi) / Nat.gcd m n) := by
  let d : ℕ := Nat.gcd m n
  let m' : ℕ := m / d
  let n' : ℕ := n / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left n hm
  have hm_eq : d * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hn_eq : d * n' = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  calc
    chebyshevLissajous n m δ = chebyshevLissajous (d * n') (d * m') δ := by rw [hn_eq, hm_eq]
    _ = MvPolynomial.aeval
          ![(Polynomial.Chebyshev.T ℝ n').aeval (MvPolynomial.X 0),
            (Polynomial.Chebyshev.T ℝ m').aeval (MvPolynomial.X 1)]
          (chebyshevLissajous d d δ) :=
      (aeval_T_chebyshevLissajous d n' m' δ).symm
    _ = MvPolynomial.C (4 ^ (d - 1) : ℝ) *
          ∏ k ∈ Finset.Icc 1 d,
            chebyshevLissajous n' m' ((δ + 2 * k * Real.pi) / d) := by
      rw [chebyshevLissajous_diag_eq_prod_ellipseFactor hd δ, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun k _hk ↦ ?_
      exact aeval_T_ellipseFactor n' m' ((δ + 2 * k * Real.pi) / d)

private theorem div_gcd_pos_and_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    0 < Nat.gcd m n ∧
      0 < m / Nat.gcd m n ∧
      0 < n / Nat.gcd m n ∧
      (m / Nat.gcd m n).Coprime (n / Nat.gcd m n) := by
  let d : ℕ := Nat.gcd m n
  have hd : 0 < d := Nat.gcd_pos_of_pos_left n hm
  exact ⟨hd,
    Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)) hd,
    Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right m n)) hd,
    Nat.coprime_div_gcd_div_gcd hd⟩

/-- For positive integers `m` and `n` and any real phase `δ` with $\sin\delta \neq 0$, each factor
`chebyshevLissajousComplex (n / gcd m n) (m / gcd m n) ((δ + 2 * k * π) / gcd m n)` in the
greatest-common-divisor factorization is irreducible over `ℂ`. -/
theorem irreducible_factor_chebyshevLissajous_gcd {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {δ : ℝ}
    (hsin : Real.sin δ ≠ 0) (k : ℕ) :
    Irreducible
      (chebyshevLissajousComplex (n / Nat.gcd m n) (m / Nat.gcd m n)
        ((δ + 2 * k * Real.pi) / Nat.gcd m n)) := by
  obtain ⟨hd, hm', hn', hcop'⟩ := div_gcd_pos_and_coprime hm hn
  have hsin' : Real.sin ((δ + 2 * (k : ℝ) * Real.pi) / Nat.gcd m n) ≠ 0 := by
    simpa using sin_div_ne_zero_of_sin_ne_zero hd hsin (k : ℤ)
  exact irreducible_chebyshevLissajousComplex_of_coprime hm' hn' hcop' hsin'

/-- For positive integers `m` and `n` and any real phase `δ` with $\sin\delta \neq 0$, the real
zero locus of `chebyshevLissajous n m δ` in `ℝ × ℝ` is the indexed union of $d = \gcd(m, n)$
coprime Lissajous curves. -/
theorem realZeroLocus_chebyshevLissajous_eq_biUnion {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {δ : ℝ}
    (hsin : Real.sin δ ≠ 0) :
    realZeroLocus (chebyshevLissajous n m δ) =
      ⋃ k ∈ Finset.Icc 1 (Nat.gcd m n),
        lissajousCurve (m / Nat.gcd m n) (n / Nat.gcd m n) 0
          ((δ + 2 * k * Real.pi) / m) := by
  obtain ⟨hd, hm', hn', hcop'⟩ := div_gcd_pos_and_coprime hm hn
  have hm_eq : (Nat.gcd m n : ℝ) * ((m / Nat.gcd m n : ℕ) : ℝ) = (m : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  rw [chebyshevLissajous_eq_prod_gcd hm δ, realZeroLocus_C_mul (by positivity),
    realZeroLocus_finset_prod]
  refine Set.iUnion₂_congr fun k _hk ↦ ?_
  have hsin_k : Real.sin ((δ + 2 * (k : ℝ) * Real.pi) / Nat.gcd m n) ≠ 0 := by
    simpa using sin_div_ne_zero_of_sin_ne_zero hd hsin (k : ℤ)
  rw [realZeroLocus_chebyshevLissajous_eq_lissajousCurve_of_coprime hm' hn' hcop' hsin_k, div_div,
    hm_eq]

/-- For positive integers `m` and `n` and any real phase `δ` with $\sin\delta \neq 0$, the
unrestricted real zero locus of `chebyshevLissajous n m δ` in `ℝ × ℝ` is the union of a finite
collection of Lissajous curves. -/
theorem exists_finset_isLissajousCurve_realZeroLocus_chebyshevLissajous {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) {δ : ℝ} (hsin : Real.sin δ ≠ 0) :
    ∃ S : Finset (Set (ℝ × ℝ)),
      (∀ C ∈ S, IsLissajousCurve C) ∧
        realZeroLocus (chebyshevLissajous n m δ) = ⋃ C ∈ S, C := by
  classical
  obtain ⟨_hd, hm', hn', hcop'⟩ := div_gcd_pos_and_coprime hm hn
  let d : ℕ := Nat.gcd m n
  let curveFn : ℕ → Set (ℝ × ℝ) := fun k ↦
    lissajousCurve (m / d) (n / d) 0 ((δ + 2 * k * Real.pi) / m)
  refine ⟨(Finset.Icc 1 d).image curveFn, ?_, ?_⟩
  · intro C hC
    obtain ⟨k, _hk, rfl⟩ := Finset.mem_image.mp hC
    exact isLissajousCurve_lissajousCurve hm' hn' hcop' 0 _
  · rw [realZeroLocus_chebyshevLissajous_eq_biUnion hm hn hsin, Finset.set_biUnion_finset_image]

/-! ### Degenerate Chebyshev polynomial factorizations -/

private theorem T_mul_aeval_X (d k : ℕ) (i : Fin 2) :
    (Polynomial.Chebyshev.T ℝ d).aeval
        ((Polynomial.Chebyshev.T ℝ k).aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ)) =
      (Polynomial.Chebyshev.T ℝ (d * k : ℕ)).aeval
        (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) := by
  rw [Polynomial.Chebyshev.aeval_T, Polynomial.Chebyshev.aeval_T, Polynomial.Chebyshev.aeval_T,
    Nat.cast_mul, Polynomial.Chebyshev.T_mul, Polynomial.eval_comp]

private theorem T_two_mul_aeval_X (k : ℕ) (i : Fin 2) :
    (Polynomial.Chebyshev.T ℝ (2 * k : ℕ)).aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) =
      2 * (Polynomial.Chebyshev.T ℝ k).aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) ^ 2 -
        1 := by
  have h2 : ((2 : ℕ) : ℤ) = 2 := rfl
  rw [← T_mul_aeval_X 2 k i, h2, Polynomial.Chebyshev.T_two]
  simp [map_sub, map_mul, map_pow, map_ofNat]

/-- When $\gcd(m, n) = 2e + 1$ with $e > 0$, the Chebyshev difference $T_n(x) - T_m(y)$ factors as
$4^e (T_{n'}(x) - T_{m'}(y))$ times the product of $e$ coprime Chebyshev-Lissajous polynomials,
where $m' = m / \gcd(m, n)$ and $n' = n / \gcd(m, n)$. -/
theorem T_sub_T_eq_prod_of_gcd_odd {m n e : ℕ} (he : 0 < e) (hd : Nat.gcd m n = 2 * e + 1) :
    (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) -
        (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1) =
      MvPolynomial.C (4 ^ e : ℝ) *
        ((Polynomial.Chebyshev.T ℝ (n / Nat.gcd m n : ℕ)).aeval (MvPolynomial.X 0) -
          (Polynomial.Chebyshev.T ℝ (m / Nat.gcd m n : ℕ)).aeval (MvPolynomial.X 1)) *
        ∏ k ∈ Finset.Icc 1 e,
          chebyshevLissajous (n / Nat.gcd m n) (m / Nat.gcd m n)
            (2 * k * Real.pi / (2 * e + 1)) := by
  let d : ℕ := Nat.gcd m n
  let m' : ℕ := m / d
  let n' : ℕ := n / d
  let w : Fin 2 → MvPolynomial (Fin 2) ℝ :=
    ![(Polynomial.Chebyshev.T ℝ n').aeval (MvPolynomial.X 0),
      (Polynomial.Chebyshev.T ℝ m').aeval (MvPolynomial.X 1)]
  let φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ := MvPolynomial.aeval w
  have hsub := congrArg φ (T_odd_sub_T_odd_eq_prod_ellipseFactor he)
  have hlhs :
      φ ((Polynomial.Chebyshev.T ℝ (2 * e + 1 : ℕ)).aeval (MvPolynomial.X 0) -
            (Polynomial.Chebyshev.T ℝ (2 * e + 1 : ℕ)).aeval (MvPolynomial.X 1)) =
        (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) -
          (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1) := by
    rw [map_sub, show φ = MvPolynomial.aeval w from rfl, aeval_aeval_X, aeval_aeval_X]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, T_mul_aeval_X, ← hd]
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right m n), Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)]
  rw [hlhs, map_mul, map_mul, map_sub, show φ = MvPolynomial.aeval w from rfl,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
    map_prod] at hsub
  simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one] at hsub
  rw [hsub]
  congr 1
  refine Finset.prod_congr rfl fun k _hk ↦ ?_
  exact aeval_T_ellipseFactor n' m' (2 * k * Real.pi / (2 * e + 1))

/-- When $\gcd(m, n) = 2e + 1$ with $e > 0$, the Chebyshev sum $T_n(x) + T_m(y)$ factors as
$4^e (T_{n'}(x) + T_{m'}(y))$ times the product of $e$ coprime Chebyshev-Lissajous polynomials,
where $m' = m / \gcd(m, n)$ and $n' = n / \gcd(m, n)$. -/
theorem T_add_T_eq_prod_of_gcd_odd {m n e : ℕ} (he : 0 < e) (hd : Nat.gcd m n = 2 * e + 1) :
    (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) +
        (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1) =
      MvPolynomial.C (4 ^ e : ℝ) *
        ((Polynomial.Chebyshev.T ℝ (n / Nat.gcd m n : ℕ)).aeval (MvPolynomial.X 0) +
          (Polynomial.Chebyshev.T ℝ (m / Nat.gcd m n : ℕ)).aeval (MvPolynomial.X 1)) *
        ∏ k ∈ Finset.Icc 1 e,
          chebyshevLissajous (n / Nat.gcd m n) (m / Nat.gcd m n)
            (Real.pi - 2 * k * Real.pi / (2 * e + 1)) := by
  let d : ℕ := Nat.gcd m n
  let m' : ℕ := m / d
  let n' : ℕ := n / d
  let w : Fin 2 → MvPolynomial (Fin 2) ℝ :=
    ![(Polynomial.Chebyshev.T ℝ n').aeval (MvPolynomial.X 0),
      (Polynomial.Chebyshev.T ℝ m').aeval (MvPolynomial.X 1)]
  let φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ := MvPolynomial.aeval w
  have hadd := congrArg φ (T_odd_add_T_odd_eq_prod_ellipseFactor he)
  have hlhs :
      φ ((Polynomial.Chebyshev.T ℝ (2 * e + 1 : ℕ)).aeval (MvPolynomial.X 0) +
            (Polynomial.Chebyshev.T ℝ (2 * e + 1 : ℕ)).aeval (MvPolynomial.X 1)) =
        (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) +
          (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1) := by
    rw [map_add, show φ = MvPolynomial.aeval w from rfl, aeval_aeval_X, aeval_aeval_X]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, T_mul_aeval_X, ← hd]
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right m n), Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)]
  rw [hlhs, map_mul, map_mul, map_add, show φ = MvPolynomial.aeval w from rfl,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
    map_prod] at hadd
  simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one] at hadd
  rw [hadd]
  congr 1
  refine Finset.prod_congr rfl fun k _hk ↦ ?_
  exact aeval_T_ellipseFactor n' m' (Real.pi - 2 * k * Real.pi / (2 * e + 1))

/-- Double-frequency sum identity $T_{2n_1}(x) + T_{2m_1}(y) = 2(T_{n_1}(x)^2 + T_{m_1}(y)^2 - 1)$
expressed in terms of `chebyshevLissajous n₁ m₁ (π / 2)`. -/
theorem T_two_mul_add_T_two_mul (n₁ m₁ : ℕ) :
    (Polynomial.Chebyshev.T ℝ (2 * n₁ : ℕ)).aeval (MvPolynomial.X 0) +
        (Polynomial.Chebyshev.T ℝ (2 * m₁ : ℕ)).aeval (MvPolynomial.X 1) =
      MvPolynomial.C 2 * chebyshevLissajous n₁ m₁ (Real.pi / 2) := by
  rw [T_two_mul_aeval_X, T_two_mul_aeval_X, chebyshevLissajous_pi_div_two, map_ofNat]
  ring

/-- Dyadic Chebyshev difference identity
$T_{2n_1}(x) - T_{2m_1}(y) = 2 (T_{n_1}(x) - T_{m_1}(y)) (T_{n_1}(x) + T_{m_1}(y))$. -/
theorem T_two_mul_sub_T_two_mul (n₁ m₁ : ℕ) :
    ((Polynomial.Chebyshev.T ℝ (2 * n₁ : ℕ)).aeval (MvPolynomial.X 0) -
        (Polynomial.Chebyshev.T ℝ (2 * m₁ : ℕ)).aeval (MvPolynomial.X 1) :
        MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.C 2 *
        ((Polynomial.Chebyshev.T ℝ n₁).aeval (MvPolynomial.X 0) -
          (Polynomial.Chebyshev.T ℝ m₁).aeval (MvPolynomial.X 1)) *
        ((Polynomial.Chebyshev.T ℝ n₁).aeval (MvPolynomial.X 0) +
          (Polynomial.Chebyshev.T ℝ m₁).aeval (MvPolynomial.X 1)) := by
  rw [T_two_mul_aeval_X, T_two_mul_aeval_X, map_ofNat]
  ring

/-- When $\gcd(m, n) = 2e$ with $e > 0$, the Chebyshev sum $T_n(x) + T_m(y)$ factors as
$2 \cdot 4^{e - 1}$ times the product of $e$ coprime Chebyshev-Lissajous polynomials, where
$m' = m / \gcd(m, n)$ and $n' = n / \gcd(m, n)$. -/
theorem T_add_T_eq_prod_of_gcd_even {m n e : ℕ} (he : 0 < e) (hd : Nat.gcd m n = 2 * e) :
    (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) +
        (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1) =
      MvPolynomial.C (2 * 4 ^ (e - 1) : ℝ) *
        ∏ k ∈ Finset.Icc 1 e,
          chebyshevLissajous (n / Nat.gcd m n) (m / Nat.gcd m n)
            ((4 * k + 1) * Real.pi / (2 * e)) := by
  let d : ℕ := Nat.gcd m n
  let m' : ℕ := m / d
  let n' : ℕ := n / d
  have hn_eq : n = 2 * (e * n') := by
    calc
      n = d * n' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)).symm
      _ = (2 * e) * n' := by dsimp [d]; rw [hd]
      _ = 2 * (e * n') := Nat.mul_assoc 2 e n'
  have hm_eq : m = 2 * (e * m') := by
    calc
      m = d * m' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).symm
      _ = (2 * e) * m' := by dsimp [d]; rw [hd]
      _ = 2 * (e * m') := Nat.mul_assoc 2 e m'
  calc
    (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) +
        (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1) =
      (Polynomial.Chebyshev.T ℝ (2 * (e * n') : ℕ)).aeval (MvPolynomial.X 0) +
        (Polynomial.Chebyshev.T ℝ (2 * (e * m') : ℕ)).aeval (MvPolynomial.X 1) := by
      rw [← hn_eq, ← hm_eq]
    _ = MvPolynomial.C 2 * chebyshevLissajous (e * n') (e * m') (Real.pi / 2) :=
      T_two_mul_add_T_two_mul (e * n') (e * m')
    _ = MvPolynomial.C 2 *
          MvPolynomial.aeval
            ![(Polynomial.Chebyshev.T ℝ n').aeval (MvPolynomial.X 0),
              (Polynomial.Chebyshev.T ℝ m').aeval (MvPolynomial.X 1)]
            (chebyshevLissajous e e (Real.pi / 2)) := by
      rw [aeval_T_chebyshevLissajous]
    _ = MvPolynomial.C (2 * 4 ^ (e - 1) : ℝ) *
          ∏ k ∈ Finset.Icc 1 e,
            chebyshevLissajous n' m' ((4 * k + 1) * Real.pi / (2 * e)) := by
      rw [T_sq_add_T_sq_sub_one_eq_prod_ellipseFactor he, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, map_prod, ← mul_assoc, ← map_mul]
      congr 1
      refine Finset.prod_congr rfl fun k _hk ↦ ?_
      exact aeval_T_ellipseFactor n' m' ((4 * k + 1) * Real.pi / (2 * e))

/-! ### Complete factorizations of $T_n(x) \mp T_m(y)$ into `ℂ`-irreducible factors -/

private theorem map_ofReal_aeval_T_X (k : ℕ) (i : Fin 2) :
    MvPolynomial.map Complex.ofRealHom
        ((Polynomial.Chebyshev.T ℝ k).aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ)) =
      (Polynomial.Chebyshev.T ℂ k).aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) := by
  rw [Polynomial.Chebyshev.aeval_T, Polynomial.Chebyshev.aeval_T]
  induction (k : ℤ) using Polynomial.Chebyshev.induct' with
  | zero => simp
  | one => simp
  | add_two q ih1 ih2 => simp [Polynomial.Chebyshev.T_add_two, ih1, ih2]
  | neg q ih => simp [ih]

private theorem irreducible_complex_T_sub_T_of_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : m.Coprime n) :
    Irreducible
      (MvPolynomial.map Complex.ofRealHom
        ((Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) -
          (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ))) := by
  rw [map_sub, map_ofReal_aeval_T_X, map_ofReal_aeval_T_X]
  refine irreducible_aeval_sub_aeval_of_coprime ?_ ?_ ?_
  · simpa using hn
  · simpa using hm
  · simpa using hcop.symm

private theorem irreducible_complex_T_add_T_of_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : m.Coprime n) :
    Irreducible
      (MvPolynomial.map Complex.ofRealHom
        ((Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) +
          (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ))) := by
  rw [map_add, map_ofReal_aeval_T_X, map_ofReal_aeval_T_X]
  refine irreducible_aeval_add_aeval_of_coprime ?_ ?_ ?_
  · simpa using hn
  · simpa using hm
  · simpa using hcop.symm

private theorem sin_two_mul_pi_div_odd_ne_zero {e k : ℕ} (hk : k ∈ Finset.Icc 1 e) :
    Real.sin (2 * k * Real.pi / (2 * e + 1)) ≠ 0 := by
  rw [Finset.mem_Icc] at hk
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hk_le : (k : ℝ) ≤ e := by exact_mod_cast hk.2
  have hden_pos : (0 : ℝ) < 2 * (e : ℝ) + 1 := by positivity
  have hpos : 0 < 2 * (k : ℝ) * Real.pi / (2 * (e : ℝ) + 1) := by positivity
  have hlt_pi : 2 * (k : ℝ) * Real.pi / (2 * (e : ℝ) + 1) < Real.pi := by
    rw [div_lt_iff₀ hden_pos]
    nlinarith [Real.pi_pos]
  exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi).ne'

private theorem sin_four_mul_add_one_pi_div_two_mul_ne_zero {e : ℕ} (he : 0 < e) (k : ℕ) :
    Real.sin ((4 * k + 1) * Real.pi / (2 * e)) ≠ 0 := by
  have harg : (4 * (k : ℝ) + 1) * Real.pi / (2 * e) =
      (Real.pi / 2 + 2 * (k : ℤ) * Real.pi) / e := by
    push_cast
    ring
  rw [harg]
  refine sin_div_ne_zero_of_sin_ne_zero he ?_ (k : ℤ)
  rw [Real.sin_pi_div_two]
  exact one_ne_zero

private theorem exists_two_mul_of_even_gcd {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (heven : Even (Nat.gcd m n)) :
    ∃ m₁ n₁ : ℕ, 0 < m₁ ∧ 0 < n₁ ∧ m₁ < m ∧ m = 2 * m₁ ∧ n = 2 * n₁ := by
  have h2d : 2 ∣ Nat.gcd m n := even_iff_two_dvd.mp heven
  obtain ⟨m₁, hm₁_eq⟩ := dvd_trans h2d (Nat.gcd_dvd_left m n)
  obtain ⟨n₁, hn₁_eq⟩ := dvd_trans h2d (Nat.gcd_dvd_right m n)
  exact ⟨m₁, n₁, by omega, by omega, by omega, hm₁_eq, hn₁_eq⟩

/-- For any positive integers `m` and `n`, the polynomial $T_n(x) + T_m(y)$ factors in
`MvPolynomial (Fin 2) ℝ` as a nonzero real constant times a product of factors whose complex
base-changes are irreducible in `MvPolynomial (Fin 2) ℂ`. -/
theorem exists_prod_irreducible_complex_T_add_T {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ (c : ℝ) (F : Multiset (MvPolynomial (Fin 2) ℝ)),
      c ≠ 0 ∧
        (∀ f ∈ F, Irreducible (MvPolynomial.map Complex.ofRealHom f)) ∧
        (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) +
            (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1) =
          MvPolynomial.C c * F.prod := by
  obtain ⟨hd, hm', hn', hcop'⟩ := div_gcd_pos_and_coprime hm hn
  let d : ℕ := Nat.gcd m n
  rcases Nat.even_or_odd d with ⟨e, he_eq⟩ | ⟨e, hd_eq⟩
  · have hd_eq : Nat.gcd m n = 2 * e := by dsimp [d] at he_eq; omega
    have he : 0 < e := by omega
    let g : ℕ → MvPolynomial (Fin 2) ℝ := fun k ↦
      chebyshevLissajous (n / d) (m / d) ((4 * k + 1) * Real.pi / (2 * e))
    refine ⟨(2 * 4 ^ (e - 1) : ℝ), (Finset.Icc 1 e).val.map g, by positivity, ?_, ?_⟩
    · intro f hf
      obtain ⟨k, _hk, rfl⟩ := Multiset.mem_map.mp hf
      rw [map_ofReal_chebyshevLissajous]
      exact irreducible_chebyshevLissajousComplex_of_coprime hm' hn' hcop'
        (sin_four_mul_add_one_pi_div_two_mul_ne_zero he k)
    · rw [T_add_T_eq_prod_of_gcd_even he hd_eq]
      rfl
  · rcases eq_or_ne e 0 with rfl | he0
    · have hcop : m.Coprime n := Nat.coprime_iff_gcd_eq_one.mpr (by simpa using hd_eq)
      let f₀ : MvPolynomial (Fin 2) ℝ :=
        (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) +
          (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1)
      refine ⟨1, {f₀}, one_ne_zero, ?_, ?_⟩
      · intro f hf
        rw [Multiset.mem_singleton.mp hf]
        exact irreducible_complex_T_add_T_of_coprime hm hn hcop
      · simp [f₀]
    · have he : 0 < e := Nat.pos_of_ne_zero he0
      let f₀ : MvPolynomial (Fin 2) ℝ :=
        (Polynomial.Chebyshev.T ℝ (n / d : ℕ)).aeval (MvPolynomial.X 0) +
          (Polynomial.Chebyshev.T ℝ (m / d : ℕ)).aeval (MvPolynomial.X 1)
      let g : ℕ → MvPolynomial (Fin 2) ℝ := fun k ↦
        chebyshevLissajous (n / d) (m / d) (Real.pi - 2 * k * Real.pi / (2 * e + 1))
      refine ⟨(4 ^ e : ℝ), f₀ ::ₘ (Finset.Icc 1 e).val.map g, by positivity, ?_, ?_⟩
      · intro f hf
        rcases Multiset.mem_cons.mp hf with rfl | hmem
        · exact irreducible_complex_T_add_T_of_coprime hm' hn' hcop'
        · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hmem
          rw [map_ofReal_chebyshevLissajous]
          refine irreducible_chebyshevLissajousComplex_of_coprime hm' hn' hcop' ?_
          rw [Real.sin_pi_sub]
          exact sin_two_mul_pi_div_odd_ne_zero hk
      · rw [T_add_T_eq_prod_of_gcd_odd he hd_eq, Multiset.prod_cons, mul_assoc]
        rfl

/-- For any positive integers `m` and `n`, the polynomial $T_n(x) - T_m(y)$ factors in
`MvPolynomial (Fin 2) ℝ` as a nonzero real constant times a product of factors whose complex
base-changes are irreducible in `MvPolynomial (Fin 2) ℂ`. -/
theorem exists_prod_irreducible_complex_T_sub_T {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ (c : ℝ) (F : Multiset (MvPolynomial (Fin 2) ℝ)),
      c ≠ 0 ∧
        (∀ f ∈ F, Irreducible (MvPolynomial.map Complex.ofRealHom f)) ∧
        (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) -
            (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1) =
          MvPolynomial.C c * F.prod := by
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    obtain ⟨_hd, hm', hn', hcop'⟩ := div_gcd_pos_and_coprime hm hn
    let d : ℕ := Nat.gcd m n
    rcases Nat.even_or_odd d with heven | ⟨e, hd_eq⟩
    · obtain ⟨m₁, n₁, hm₁_pos, hn₁_pos, hm₁_lt, hm₁_eq, hn₁_eq⟩ :=
        exists_two_mul_of_even_gcd hm hn heven
      obtain ⟨c₁, F₁, hc₁, hF₁_irr, hF₁_eq⟩ := ih m₁ hm₁_lt hm₁_pos hn₁_pos
      obtain ⟨c₂, F₂, hc₂, hF₂_irr, hF₂_eq⟩ :=
        exists_prod_irreducible_complex_T_add_T hm₁_pos hn₁_pos
      refine ⟨2 * c₁ * c₂, F₁ + F₂, mul_ne_zero (mul_ne_zero two_ne_zero hc₁) hc₂, ?_, ?_⟩
      · intro f hf
        rcases Multiset.mem_add.mp hf with hf₁ | hf₂
        · exact hF₁_irr f hf₁
        · exact hF₂_irr f hf₂
      · rw [hm₁_eq, hn₁_eq, T_two_mul_sub_T_two_mul, hF₁_eq, hF₂_eq, Multiset.prod_add, map_mul,
          map_mul]
        ring
    · rcases eq_or_ne e 0 with rfl | he0
      · have hcop : m.Coprime n := Nat.coprime_iff_gcd_eq_one.mpr (by simpa using hd_eq)
        let f₀ : MvPolynomial (Fin 2) ℝ :=
          (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) -
            (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1)
        refine ⟨1, {f₀}, one_ne_zero, ?_, ?_⟩
        · intro f hf
          rw [Multiset.mem_singleton.mp hf]
          exact irreducible_complex_T_sub_T_of_coprime hm hn hcop
        · simp [f₀]
      · have he : 0 < e := Nat.pos_of_ne_zero he0
        let f₀ : MvPolynomial (Fin 2) ℝ :=
          (Polynomial.Chebyshev.T ℝ (n / d : ℕ)).aeval (MvPolynomial.X 0) -
            (Polynomial.Chebyshev.T ℝ (m / d : ℕ)).aeval (MvPolynomial.X 1)
        let g : ℕ → MvPolynomial (Fin 2) ℝ := fun k ↦
          chebyshevLissajous (n / d) (m / d) (2 * k * Real.pi / (2 * e + 1))
        refine ⟨(4 ^ e : ℝ), f₀ ::ₘ (Finset.Icc 1 e).val.map g, by positivity, ?_, ?_⟩
        · intro f hf
          rcases Multiset.mem_cons.mp hf with rfl | hmem
          · exact irreducible_complex_T_sub_T_of_coprime hm' hn' hcop'
          · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hmem
            rw [map_ofReal_chebyshevLissajous]
            exact irreducible_chebyshevLissajousComplex_of_coprime hm' hn' hcop'
              (sin_two_mul_pi_div_odd_ne_zero hk)
        · rw [T_sub_T_eq_prod_of_gcd_odd he hd_eq, Multiset.prod_cons, mul_assoc]
          rfl

/-! ### Degenerate curve decomposition on $[-1, 1] \times [-1, 1]$ -/

/-- For all positive integers `m` and `n`, the intersection of the real zero locus of
$T_n(x) + T_m(y)$ with $[-1, 1] \times [-1, 1]$ is the union of a finite collection of Lissajous
curves. -/
theorem exists_finset_isLissajousCurve_realZeroLocus_T_add_T_inter_Icc {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) :
    ∃ S : Finset (Set (ℝ × ℝ)),
      (∀ C ∈ S, IsLissajousCurve C) ∧
        realZeroLocus
            ((Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) +
              (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1)) ∩
          (Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1) =
        ⋃ C ∈ S, C := by
  classical
  let box : Set (ℝ × ℝ) := Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1
  obtain ⟨_hd, hm', hn', hcop'⟩ := div_gcd_pos_and_coprime hm hn
  let d : ℕ := Nat.gcd m n
  rcases Nat.even_or_odd d with heven | ⟨e, hd_eq⟩
  · obtain ⟨m₁, n₁, hm₁_pos, hn₁_pos, _hm₁_lt, hm₁_eq, hn₁_eq⟩ :=
      exists_two_mul_of_even_gcd hm hn heven
    have hsin_pi2 : Real.sin (Real.pi / 2) ≠ 0 := by rw [Real.sin_pi_div_two]; exact one_ne_zero
    obtain ⟨S, hS_liss, hS_eq⟩ :=
      exists_finset_isLissajousCurve_realZeroLocus_chebyshevLissajous hm₁_pos hn₁_pos hsin_pi2
    refine ⟨S, hS_liss, ?_⟩
    rw [hm₁_eq, hn₁_eq, T_two_mul_add_T_two_mul, realZeroLocus_C_mul two_ne_zero,
      Set.inter_eq_left.mpr
        (realZeroLocus_chebyshevLissajous_subset_Icc_prod hn₁_pos hm₁_pos hsin_pi2),
      hS_eq]
  · rcases eq_or_ne e 0 with rfl | he0
    · have hcop : m.Coprime n := Nat.coprime_iff_gcd_eq_one.mpr (by simpa using hd_eq)
      let C₀ : Set (ℝ × ℝ) := lissajousCurve m n 0 (Real.pi / m)
      refine ⟨{C₀}, ?_, ?_⟩
      · intro C hC
        rw [Finset.mem_singleton.mp hC]
        exact isLissajousCurve_lissajousCurve hm hn hcop 0 (Real.pi / m)
      · rw [realZeroLocus_T_add_T_inter_Icc_eq_lissajousCurve hm hn hcop]
        simp [C₀]
    · have he : 0 < e := Nat.pos_of_ne_zero he0
      let C₀ : Set (ℝ × ℝ) := lissajousCurve (m / d) (n / d) 0 (Real.pi / (m / d : ℕ))
      let curveFn : ℕ → Set (ℝ × ℝ) := fun k ↦
        lissajousCurve (m / d) (n / d) 0
          ((Real.pi - 2 * k * Real.pi / (2 * e + 1)) / (m / d : ℕ))
      let S : Finset (Set (ℝ × ℝ)) := insert C₀ ((Finset.Icc 1 e).image curveFn)
      refine ⟨S, ?_, ?_⟩
      · intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hmem
        · exact isLissajousCurve_lissajousCurve hm' hn' hcop' 0 _
        · obtain ⟨k, _hk, rfl⟩ := Finset.mem_image.mp hmem
          exact isLissajousCurve_lissajousCurve hm' hn' hcop' 0 _
      · rw [T_add_T_eq_prod_of_gcd_odd he hd_eq, mul_assoc, realZeroLocus_C_mul (by positivity),
          realZeroLocus_mul, Set.union_inter_distrib_right,
          realZeroLocus_T_add_T_inter_Icc_eq_lissajousCurve hm' hn' hcop',
          realZeroLocus_finset_prod]
        have hprod_inter :
            (⋃ k ∈ Finset.Icc 1 e,
                realZeroLocus
                  (chebyshevLissajous (n / d) (m / d)
                    (Real.pi - 2 * k * Real.pi / (2 * e + 1)))) ∩
              box =
            ⋃ k ∈ Finset.Icc 1 e, curveFn k := by
          rw [Set.iUnion₂_inter]
          refine Set.iUnion₂_congr fun k hk ↦ ?_
          have hsin_k : Real.sin (Real.pi - 2 * k * Real.pi / (2 * e + 1)) ≠ 0 := by
            rw [Real.sin_pi_sub]
            exact sin_two_mul_pi_div_odd_ne_zero hk
          rw [realZeroLocus_chebyshevLissajous_eq_lissajousCurve_of_coprime hm' hn' hcop' hsin_k]
          exact Set.inter_eq_left.mpr (lissajousCurve_subset_Icc_prod _ _ _ _)
        change C₀ ∪ _ = ⋃ C ∈ S, C
        rw [hprod_inter]
        simp [S]

/-- For all positive integers `m` and `n`, the intersection of the real zero locus of
$T_n(x) - T_m(y)$ with $[-1, 1] \times [-1, 1]$ is the union of a finite collection of Lissajous
curves. -/
theorem exists_finset_isLissajousCurve_realZeroLocus_T_sub_T_inter_Icc {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) :
    ∃ S : Finset (Set (ℝ × ℝ)),
      (∀ C ∈ S, IsLissajousCurve C) ∧
        realZeroLocus
            ((Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) -
              (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1)) ∩
          (Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1) =
        ⋃ C ∈ S, C := by
  classical
  let box : Set (ℝ × ℝ) := Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    obtain ⟨_hd, hm', hn', hcop'⟩ := div_gcd_pos_and_coprime hm hn
    let d : ℕ := Nat.gcd m n
    rcases Nat.even_or_odd d with heven | ⟨e, hd_eq⟩
    · obtain ⟨m₁, n₁, hm₁_pos, hn₁_pos, hm₁_lt, hm₁_eq, hn₁_eq⟩ :=
        exists_two_mul_of_even_gcd hm hn heven
      obtain ⟨S₁, hS₁_liss, hS₁_eq⟩ := ih m₁ hm₁_lt hm₁_pos hn₁_pos
      obtain ⟨S₂, hS₂_liss, hS₂_eq⟩ :=
        exists_finset_isLissajousCurve_realZeroLocus_T_add_T_inter_Icc hm₁_pos hn₁_pos
      refine ⟨S₁ ∪ S₂, ?_, ?_⟩
      · intro C hC
        rcases Finset.mem_union.mp hC with hC₁ | hC₂
        · exact hS₁_liss C hC₁
        · exact hS₂_liss C hC₂
      · rw [hm₁_eq, hn₁_eq, T_two_mul_sub_T_two_mul, mul_assoc, realZeroLocus_C_mul two_ne_zero,
          realZeroLocus_mul, Set.union_inter_distrib_right, hS₁_eq, hS₂_eq,
          Finset.set_biUnion_union]
    · rcases eq_or_ne e 0 with rfl | he0
      · have hcop : m.Coprime n := Nat.coprime_iff_gcd_eq_one.mpr (by simpa using hd_eq)
        let C₀ : Set (ℝ × ℝ) := lissajousCurve m n 0 0
        refine ⟨{C₀}, ?_, ?_⟩
        · intro C hC
          rw [Finset.mem_singleton.mp hC]
          exact isLissajousCurve_lissajousCurve hm hn hcop 0 0
        · rw [realZeroLocus_T_sub_T_inter_Icc_eq_lissajousCurve hm hn hcop]
          simp [C₀]
      · have he : 0 < e := Nat.pos_of_ne_zero he0
        let C₀ : Set (ℝ × ℝ) := lissajousCurve (m / d) (n / d) 0 0
        let curveFn : ℕ → Set (ℝ × ℝ) := fun k ↦
          lissajousCurve (m / d) (n / d) 0
            ((2 * k * Real.pi / (2 * e + 1)) / (m / d : ℕ))
        let S : Finset (Set (ℝ × ℝ)) := insert C₀ ((Finset.Icc 1 e).image curveFn)
        refine ⟨S, ?_, ?_⟩
        · intro C hC
          rcases Finset.mem_insert.mp hC with rfl | hmem
          · exact isLissajousCurve_lissajousCurve hm' hn' hcop' 0 0
          · obtain ⟨k, _hk, rfl⟩ := Finset.mem_image.mp hmem
            exact isLissajousCurve_lissajousCurve hm' hn' hcop' 0 _
        · rw [T_sub_T_eq_prod_of_gcd_odd he hd_eq, mul_assoc, realZeroLocus_C_mul (by positivity),
            realZeroLocus_mul, Set.union_inter_distrib_right,
            realZeroLocus_T_sub_T_inter_Icc_eq_lissajousCurve hm' hn' hcop',
            realZeroLocus_finset_prod]
          have hprod_inter :
              (⋃ k ∈ Finset.Icc 1 e,
                  realZeroLocus
                    (chebyshevLissajous (n / d) (m / d)
                      (2 * k * Real.pi / (2 * e + 1)))) ∩
                box =
              ⋃ k ∈ Finset.Icc 1 e, curveFn k := by
            rw [Set.iUnion₂_inter]
            refine Set.iUnion₂_congr fun k hk ↦ ?_
            have hsin_k : Real.sin (2 * k * Real.pi / (2 * e + 1)) ≠ 0 :=
              sin_two_mul_pi_div_odd_ne_zero hk
            rw [realZeroLocus_chebyshevLissajous_eq_lissajousCurve_of_coprime hm' hn' hcop' hsin_k]
            exact Set.inter_eq_left.mpr (lissajousCurve_subset_Icc_prod _ _ _ _)
          change C₀ ∪ _ = ⋃ C ∈ S, C
          rw [hprod_inter]
          simp [S]

/-! ### Unrestricted `ℝ × ℝ` hyperbolic branches and parity characterization -/

private theorem one_lt_cosh_of_pos {k : ℕ} (hk : 0 < k) : 1 < Real.cosh (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hexp_gt : 1 < Real.exp (k : ℝ) := Real.one_lt_exp_iff.mpr hk_pos
  have hexp_pos : 0 < Real.exp (k : ℝ) := Real.exp_pos (k : ℝ)
  have hexp_inv : Real.exp (-(k : ℝ)) * Real.exp (k : ℝ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hident : 2 * Real.exp (k : ℝ) * (Real.cosh (k : ℝ) - 1) = (Real.exp (k : ℝ) - 1) ^ 2 := by
    rw [Real.cosh_eq]
    linear_combination hexp_inv
  have hsq_pos : 0 < (Real.exp (k : ℝ) - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hexp_gt)
  have hsub_pos : 0 < Real.cosh (k : ℝ) - 1 := by
    refine pos_of_mul_pos_right ?_ (by positivity : 0 ≤ 2 * Real.exp (k : ℝ))
    rwa [hident]
  linarith

private theorem biUnion_subset_Icc_prod_of_isLissajousCurve {S : Finset (Set (ℝ × ℝ))}
    (hS : ∀ C ∈ S, IsLissajousCurve C) :
    (⋃ C ∈ S, C) ⊆ Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1 := by
  intro p hp
  obtain ⟨C, hC_mem, hpC⟩ := Set.mem_iUnion₂.mp hp
  exact (hS C hC_mem).subset_Icc_prod hpC

/-- Concrete witness for $(m, n) = (1, 1)$ showing that $(2, 2)$ lies in the unrestricted real zero
locus of $T_1(x) - T_1(y)$ in `ℝ × ℝ` while lying outside $[-1, 1] \times [-1, 1]$. -/
theorem two_two_mem_realZeroLocus_T_one_sub_T_one :
    ((2 : ℝ), (2 : ℝ)) ∈
        realZeroLocus
          ((Polynomial.Chebyshev.T ℝ 1).aeval (MvPolynomial.X 0) -
            (Polynomial.Chebyshev.T ℝ 1).aeval (MvPolynomial.X 1)) ∧
      ((2 : ℝ), (2 : ℝ)) ∉ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · simp [mem_realZeroLocus_iff]
  · intro hmem
    have hle : (2 : ℝ) ≤ 1 := hmem.1.2
    norm_num at hle

/-- Concrete witness for $(m, n) = (1, 1)$ showing that $(2, -2)$ lies in the unrestricted real
zero locus of $T_1(x) + T_1(y)$ in `ℝ × ℝ` while lying outside $[-1, 1] \times [-1, 1]$. -/
theorem two_neg_two_mem_realZeroLocus_T_one_add_T_one :
    ((2 : ℝ), (-2 : ℝ)) ∈
        realZeroLocus
          ((Polynomial.Chebyshev.T ℝ 1).aeval (MvPolynomial.X 0) +
            (Polynomial.Chebyshev.T ℝ 1).aeval (MvPolynomial.X 1)) ∧
      ((2 : ℝ), (-2 : ℝ)) ∉ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · simp [mem_realZeroLocus_iff]
  · intro hmem
    have hle : (2 : ℝ) ≤ 1 := hmem.1.2
    norm_num at hle

/-- For any positive integers `m` and `n`, the unrestricted real zero locus of $T_n(x) - T_m(y)$ in
`ℝ × ℝ` is not a union of finitely many Lissajous curves, because $(\cosh m, \cosh n)$ lies on the
real zero locus with both coordinates strictly exceeding $1$. -/
theorem not_exists_finset_isLissajousCurve_realZeroLocus_T_sub_T {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) :
    ¬ ∃ S : Finset (Set (ℝ × ℝ)),
        (∀ C ∈ S, IsLissajousCurve C) ∧
          realZeroLocus
              ((Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) -
                (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1)) =
            ⋃ C ∈ S, C := by
  rintro ⟨S, hS_liss, hS_eq⟩
  let p : ℝ × ℝ := (Real.cosh (m : ℝ), Real.cosh (n : ℝ))
  have hp_zero :
      p ∈ realZeroLocus
          ((Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) -
            (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1)) := by
    rw [mem_realZeroLocus_iff, map_sub, eval_aeval_X, eval_aeval_X]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.Chebyshev.T_real_cosh,
      Int.cast_natCast]
    have hmul : (n : ℝ) * (m : ℝ) = (m : ℝ) * (n : ℝ) := mul_comm _ _
    rw [hmul, sub_self]
  rw [hS_eq] at hp_zero
  have hp_box := biUnion_subset_Icc_prod_of_isLissajousCurve hS_liss hp_zero
  have hsum_le : p.1 + p.2 ≤ 2 := by linarith [hp_box.1.2, hp_box.2.2]
  have hsum_gt : 2 < p.1 + p.2 := by
    dsimp [p]
    linarith [one_lt_cosh_of_pos hm, one_lt_cosh_of_pos hn]
  linarith

/-- For positive integers `m` and `n`, the unrestricted real zero locus of $T_n(x) + T_m(y)$ in
`ℝ × ℝ` is a union of finitely many Lissajous curves if and only if both `m` and `n` are even. -/
theorem exists_finset_isLissajousCurve_realZeroLocus_T_add_T_iff {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) :
    (∃ S : Finset (Set (ℝ × ℝ)),
        (∀ C ∈ S, IsLissajousCurve C) ∧
          realZeroLocus
              ((Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) +
                (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1)) =
            ⋃ C ∈ S, C) ↔
      Even m ∧ Even n := by
  refine ⟨fun ⟨S, hS_liss, hS_eq⟩ ↦ ⟨?_, ?_⟩, fun ⟨hm_even, hn_even⟩ ↦ ?_⟩
  · by_contra hm_not_even
    have hm_odd : Odd (m : ℤ) := by
      obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hm_not_even
      exact ⟨k, by push_cast; ring⟩
    let p : ℝ × ℝ := (Real.cosh (m : ℝ), -Real.cosh (n : ℝ))
    have hp_zero :
        p ∈ realZeroLocus
            ((Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) +
              (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1)) := by
      rw [mem_realZeroLocus_iff, map_add, eval_aeval_X, eval_aeval_X]
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.Chebyshev.T_eval_neg,
        Int.negOnePow_odd _ hm_odd, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        Polynomial.Chebyshev.T_real_cosh, Int.cast_natCast]
      have hmul : (n : ℝ) * (m : ℝ) = (m : ℝ) * (n : ℝ) := mul_comm _ _
      rw [hmul]
      ring
    rw [hS_eq] at hp_zero
    have hp_box := biUnion_subset_Icc_prod_of_isLissajousCurve hS_liss hp_zero
    linarith [hp_box.1.2, one_lt_cosh_of_pos hm]
  · by_contra hn_not_even
    have hn_odd : Odd (n : ℤ) := by
      obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hn_not_even
      exact ⟨k, by push_cast; ring⟩
    let q : ℝ × ℝ := (-Real.cosh (m : ℝ), Real.cosh (n : ℝ))
    have hq_zero :
        q ∈ realZeroLocus
            ((Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) +
              (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1)) := by
      rw [mem_realZeroLocus_iff, map_add, eval_aeval_X, eval_aeval_X]
      simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.Chebyshev.T_eval_neg,
        Int.negOnePow_odd _ hn_odd, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        Polynomial.Chebyshev.T_real_cosh, Int.cast_natCast]
      have hmul : (n : ℝ) * (m : ℝ) = (m : ℝ) * (n : ℝ) := mul_comm _ _
      rw [hmul]
      ring
    rw [hS_eq] at hq_zero
    have hq_box := biUnion_subset_Icc_prod_of_isLissajousCurve hS_liss hq_zero
    linarith [hq_box.2.2, one_lt_cosh_of_pos hn]
  · obtain ⟨m₁, hm₁_eq⟩ := even_iff_two_dvd.mp hm_even
    obtain ⟨n₁, hn₁_eq⟩ := even_iff_two_dvd.mp hn_even
    have hm₁_pos : 0 < m₁ := by omega
    have hn₁_pos : 0 < n₁ := by omega
    have hsin_pi2 : Real.sin (Real.pi / 2) ≠ 0 := by rw [Real.sin_pi_div_two]; exact one_ne_zero
    obtain ⟨S, hS_liss, hS_eq⟩ :=
      exists_finset_isLissajousCurve_realZeroLocus_chebyshevLissajous hm₁_pos hn₁_pos hsin_pi2
    refine ⟨S, hS_liss, ?_⟩
    rw [hm₁_eq, hn₁_eq, T_two_mul_add_T_two_mul, realZeroLocus_C_mul two_ne_zero, hS_eq]

end Papers.arxiv_2204_00083
