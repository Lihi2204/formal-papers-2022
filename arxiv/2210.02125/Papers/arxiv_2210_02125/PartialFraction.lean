module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Álvarez-Vizoso, Carlos Beltrán,
   Diego Cuevas, Ignacio Santamarıa, Vit Tucek, Gunnar Peters, "Statistical characterization of
   the chordal product determinant of Grassmannian codes", arXiv:2210.02125 (v1),
   https://arxiv.org/abs/2210.02125. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02125.MomentInversion
public import TauCeti.Probability.Distributions.Hypoexponential.PartialFractions

/-!
# General Partial-Fraction PDF and CDF of the Chordal Product (`arXiv:2210.02125v1`)

This module formalizes the general-$M$ partial-fraction procedure of Section 3 (Corollary 4
, `Gilbert.tex:369–382, 396–437`) from:
* Javier Álvarez-Vizoso, Carlos Beltrán, Diego Cuevas, Ignacio Santamaría, Vít Tuček, and
  Gunnar Peters, *"Statistical characterization of the chordal product determinant of Grassmannian
  codes"*, `arXiv:2210.02125v1` (2022).

## Main Results

1. **Denominator polynomial and rational moment expansion (unnumbered displays at
   `Gilbert.tex:402–406`)**:
   * `chordalProductDenomPoly`, `chordalProductDenomPoly_eq_prod_range`,
     `chordalProductMomentFormula_eq_prod_rat`, and
     `chordalProductMomentFormula_eq_chordalProductDenomPoly_div`.
2. **Existence and uniqueness of partial-fraction coefficients (`Gilbert.tex:377–381, 411–418`)**:
   * `chordalProductPartialFractionCoeffA`, `chordalProductPartialFractionCoeffB`: canonical
     partial-fraction coefficients constructed via `TauCeti.Probability.hypoexponentialCoeff`.
   * `chordalProductPartialFractionPolyLHS_coeffA_coeffB`: proof that the canonical coefficients
     satisfy the $M^2$-coefficient polynomial identity `= 1` identically on $\mathbb{R}$.
   * `chordalProductPartialFractionPolyLHS_coeffs_unique` and
     `existsUnique_chordalProductPartialFractionCoeffs`: uniqueness of the $M^2$ coefficients.
3. **General-$M$ Corollary 4 (, `Gilbert.tex:369–382, 420–437`)**:
   * `continuous_chordalProductPartialFractionPDF`: global continuity on $\mathbb{R}$ for
     $2M \le T$.
   * `integral_pow_mul_chordalProductPartialFractionPDF_eq` (`Gilbert.tex:426, 429–435`) and
     `integral_pow_mul_chordalProductPartialFractionPDF_eq_momentFormula`.
   * `map_chordalProduct_eq_withDensity_partialFractionPDF_of_poly` and
     `map_chordalProduct_eq_withDensity_chordalProductPartialFractionPDFCanonical`: nonnegativity on
     $[0, 1]$, exact Lebesgue PDF, and integral CDF representation for arbitrary $M \ge 1$ and
     $2M \le T$.
-/

@[expose] public section

namespace Papers.arxiv_2210_02125

open MeasureTheory ProbabilityTheory Complex Matrix Real Set Filter Topology
open scoped ENNReal NNReal Real Interval
open TauCeti (finiteGrassmannian)

/-! ### 1. Denominator Polynomial and Rational Moment Representation -/

/-- Ratio of shifted Gamma functions $\Gamma(s) / \Gamma(s - M) = \prod_{k=0}^{M-1} (s - 1 - k)$
for any real $s > M$. -/
lemma gamma_div_gamma_sub_nat (s : ℝ) : ∀ (M : ℕ), (M : ℝ) < s →
    Real.Gamma s / Real.Gamma (s - (M : ℝ)) = ∏ k ∈ Finset.range M, (s - 1 - (k : ℝ))
  | 0, hs => by
    simp only [Nat.cast_zero, sub_zero, Finset.range_zero, Finset.prod_empty]
    have hs0 : 0 < s := by simpa using hs
    exact div_self (Real.Gamma_pos_of_pos hs0).ne'
  | M + 1, hs => by
    have hsM : (M : ℝ) < s := by push_cast at hs; linarith
    have hpos : 0 < s - 1 - (M : ℝ) := by push_cast at hs; linarith
    have hstep : Real.Gamma (s - (M : ℝ)) =
        (s - 1 - (M : ℝ)) * Real.Gamma (s - ((M + 1 : ℕ) : ℝ)) := by
      have harg1 : s - (M : ℝ) = (s - 1 - (M : ℝ)) + 1 := by ring
      have harg2 : s - ((M + 1 : ℕ) : ℝ) = s - 1 - (M : ℝ) := by push_cast; ring
      rw [harg1, harg2, Real.Gamma_add_one hpos.ne']
    have hne1 : Real.Gamma (s - ((M + 1 : ℕ) : ℝ)) ≠ 0 := by
      have harg2 : s - ((M + 1 : ℕ) : ℝ) = s - 1 - (M : ℝ) := by push_cast; ring
      rw [harg2]
      exact (Real.Gamma_pos_of_pos hpos).ne'
    have hne2 : s - 1 - (M : ℝ) ≠ 0 := hpos.ne'
    rw [Finset.prod_range_succ, ← gamma_div_gamma_sub_nat s M hsM, hstep]
    field_simp

/-- Explicit rational-product expansion of `chordalProductMomentFormula M T p`:
for $2M \le T$ and $p > 2M - T - 1$,
$$\mathcal{M}_p(T, M) =
  \prod_{j=0}^{M-1} \frac{\prod_{k=0}^{M-1} (T - j - 1 - k)}
    {\prod_{k=0}^{M-1} (T + p - j - 1 - k)}.$$ -/
theorem chordalProductMomentFormula_eq_prod_rat {M T : ℕ} (h2M : 2 * M ≤ T) {p : ℝ}
    (hp : 2 * (M : ℝ) - (T : ℝ) - 1 < p) :
    chordalProductMomentFormula M T p =
      ∏ j ∈ Finset.range M,
        (∏ k ∈ Finset.range M, ((T : ℝ) - (j : ℝ) - 1 - (k : ℝ))) /
        (∏ k ∈ Finset.range M, ((T : ℝ) + p - (j : ℝ) - 1 - (k : ℝ))) := by
  rw [chordalProductMomentFormula_def]
  refine Finset.prod_congr rfl (fun j hj ↦ ?_)
  have hjM : j < M := Finset.mem_range.mp hj
  have hj_real : (j : ℝ) ≤ (M : ℝ) - 1 := by
    have : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hjM
    linarith
  have hT_real : (2 : ℝ) * (M : ℝ) ≤ (T : ℝ) := by exact_mod_cast h2M
  have hs1 : (M : ℝ) < (T : ℝ) - (j : ℝ) := by linarith
  have hs2 : (M : ℝ) < (T : ℝ) + p - (j : ℝ) := by linarith
  have hc1 : ((T - j : ℕ) : ℝ) = (T : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
  have hc2 : ((T - M - j : ℕ) : ℝ) = (T : ℝ) - (j : ℝ) - (M : ℝ) := by
    have hsub : T - M - j = T - (M + j) := Nat.sub_sub T M j
    rw [hsub, Nat.cast_sub (by omega), Nat.cast_add]
    ring
  have hc3 : ((T - M - j : ℕ) : ℝ) + p = (T : ℝ) + p - (j : ℝ) - (M : ℝ) := by
    rw [hc2]; ring
  have hc4 : ((T - j : ℕ) : ℝ) + p = (T : ℝ) + p - (j : ℝ) := by
    rw [hc1]; ring
  rw [hc3, hc4, hc1, hc2,
    ← gamma_div_gamma_sub_nat ((T : ℝ) - (j : ℝ)) M hs1,
    ← gamma_div_gamma_sub_nat ((T : ℝ) + p - (j : ℝ)) M hs2]
  have h1 : (0 : ℝ) < Real.Gamma ((T : ℝ) - (j : ℝ) - (M : ℝ)) :=
    Real.Gamma_pos_of_pos (by linarith)
  have h2 : (0 : ℝ) < Real.Gamma ((T : ℝ) + p - (j : ℝ) - (M : ℝ)) :=
    Real.Gamma_pos_of_pos (by linarith)
  have h3 : (0 : ℝ) < Real.Gamma ((T : ℝ) + p - (j : ℝ)) :=
    Real.Gamma_pos_of_pos (by linarith)
  have h1_ne := h1.ne'
  have h2_ne := h2.ne'
  have h3_ne := h3.ne'
  field_simp

/-- The denominator polynomial $D_M(x)$ of the moment function $\mathcal{M}_p(T, M)$:
$$D_M(x) = \prod_{m=1}^M (x - m)^m \prod_{m=1}^{M-1} (x - M - m)^{M - m}.$$ -/
def chordalProductDenomPoly (M : ℕ) (x : ℝ) : ℝ :=
  (∏ m ∈ Finset.Icc 1 M, (x - (m : ℝ)) ^ m) *
    (∏ m ∈ Finset.Icc 1 (M - 1), (x - (M : ℝ) - (m : ℝ)) ^ (M - m))

private lemma prod_Icc_one_eq_prod_range {α : Type*} [CommMonoid α] (f : ℕ → α) :
    ∀ n : ℕ, (∏ m ∈ Finset.Icc 1 n, f m) = ∏ j ∈ Finset.range n, f (j + 1)
  | 0 => by simp
  | n + 1 => by
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.prod_insert hnotmem, prod_Icc_one_eq_prod_range f n,
      Finset.prod_range_succ, mul_comm]

/-- **Diagonal product factorization of $D_M(x)$**:
$$D_M(x) = \prod_{m=1}^M (x - m)^m \prod_{m=1}^{M-1} (x - M - m)^{M - m}
  = \prod_{j=0}^{M-1} \prod_{k=0}^{M-1} (x - j - 1 - k).$$ -/
theorem chordalProductDenomPoly_eq_prod_range : ∀ (M : ℕ) (x : ℝ),
    chordalProductDenomPoly M x =
      ∏ j ∈ Finset.range M, ∏ k ∈ Finset.range M, (x - (j : ℝ) - 1 - (k : ℝ))
  | 0, _ => by simp [chordalProductDenomPoly]
  | M + 1, x => by
    have ih := chordalProductDenomPoly_eq_prod_range M x
    unfold chordalProductDenomPoly at ih ⊢
    rw [prod_Icc_one_eq_prod_range _ (M + 1), Nat.add_sub_cancel,
      prod_Icc_one_eq_prod_range _ M]
    rw [prod_Icc_one_eq_prod_range _ M,
      prod_Icc_one_eq_prod_range _ (M - 1)] at ih
    rw [Finset.prod_range_succ
      (fun j ↦ ∏ k ∈ Finset.range (M + 1), (x - (j : ℝ) - 1 - (k : ℝ))) M]
    have hinner : (∏ j ∈ Finset.range M, ∏ k ∈ Finset.range (M + 1),
          (x - (j : ℝ) - 1 - (k : ℝ))) =
        (∏ j ∈ Finset.range M, ∏ k ∈ Finset.range M, (x - (j : ℝ) - 1 - (k : ℝ))) *
          (∏ j ∈ Finset.range M, (x - (j : ℝ) - 1 - (M : ℝ))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun j _ ↦ Finset.prod_range_succ _ M)
    rw [hinner, Finset.prod_range_succ (fun k ↦ x - ((M : ℕ) : ℝ) - 1 - (k : ℝ)) M, ← ih]
    rcases M with _ | M
    · simp
    · rw [Finset.prod_range_succ (fun j ↦ (x - ((j + 1 : ℕ) : ℝ)) ^ (j + 1)) (M + 1)]
      simp only [Nat.add_sub_cancel]
      have hsym : (∏ j ∈ Finset.range (M + 1), (x - (j : ℝ) - 1 - ((M + 1 : ℕ) : ℝ))) =
          ∏ j ∈ Finset.range (M + 1), (x - ((M + 1 : ℕ) : ℝ) - 1 - (j : ℝ)) :=
        Finset.prod_congr rfl (fun j _ ↦ by ring)
      rw [hsym]
      have hsq : (∏ j ∈ Finset.range M,
            (x - ((M + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) ^ (M + 1 - (j + 1))) *
            ((∏ j ∈ Finset.range (M + 1), (x - ((M + 1 : ℕ) : ℝ) - 1 - (j : ℝ))) *
              (∏ k ∈ Finset.range (M + 1), (x - ((M + 1 : ℕ) : ℝ) - 1 - (k : ℝ)))) *
            (x - ((M + 1 : ℕ) : ℝ) - 1 - ((M + 1 : ℕ) : ℝ)) =
          (x - ((M + 1 + 1 : ℕ) : ℝ)) ^ (M + 1 + 1) *
            ∏ j ∈ Finset.range (M + 1),
              (x - ((M + 1 + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) ^ (M + 1 + 1 - (j + 1)) := by
        rw [← Finset.prod_mul_distrib]
        have hcomb : (∏ j ∈ Finset.range (M + 1),
              ((x - ((M + 1 : ℕ) : ℝ) - 1 - (j : ℝ)) *
                (x - ((M + 1 : ℕ) : ℝ) - 1 - (j : ℝ)))) =
            (x - ((M + 1 + 1 : ℕ) : ℝ)) ^ 2 *
              ∏ j ∈ Finset.range M,
                (x - ((M + 1 + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) ^ 2 := by
          rw [Finset.prod_range_succ', mul_comm]
          congr 1
          · push_cast; ring
          · refine Finset.prod_congr rfl (fun j _ ↦ ?_)
            push_cast; ring
        rw [hcomb, ← mul_assoc,
          mul_right_comm _ ((x - ((M + 1 + 1 : ℕ) : ℝ)) ^ 2),
          ← Finset.prod_mul_distrib]
        have hmerge : (∏ x_1 ∈ Finset.range M,
              (x - ((M + 1 : ℕ) : ℝ) - ((x_1 + 1 : ℕ) : ℝ)) ^ (M + 1 - (x_1 + 1)) *
                (x - ((M + 1 + 1 : ℕ) : ℝ) - ((x_1 + 1 : ℕ) : ℝ)) ^ 2) =
            (x - ((M + 1 + 1 : ℕ) : ℝ)) ^ M *
              ∏ j ∈ Finset.range M,
                (x - ((M + 1 + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) ^
                  (M + 1 + 1 - (j + 1)) := by
          have h1 : (∏ j ∈ Finset.range M,
                (x - ((M + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) ^ (M + 1 - (j + 1))) *
              (∏ j ∈ Finset.range M,
                (x - ((M + 1 + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) ^ 2) =
              (x - ((M + 1 + 1 : ℕ) : ℝ)) ^ M *
                ∏ j ∈ Finset.range M,
                  (x - ((M + 1 + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) ^
                    (M + 1 + 1 - (j + 1)) := by
            rcases M with _ | M'
            · simp
            · rw [Finset.prod_range_succ' _ M',
                Finset.prod_range_succ (fun j ↦
                  (x - ((M' + 1 + 1 + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) ^ 2) M']
              have hbase0 : (x - ((M' + 1 + 1 : ℕ) : ℝ) - ((0 + 1 : ℕ) : ℝ)) ^
                  (M' + 1 + 1 - (0 + 1)) =
                  (x - ((M' + 1 + 1 + 1 : ℕ) : ℝ)) ^ (M' + 1) := by
                have hsub0 : M' + 1 + 1 - (0 + 1) = M' + 1 := by omega
                rw [hsub0]
                congr 1; push_cast; ring
              rw [hbase0]
              have hshift : (∏ k ∈ Finset.range M',
                    (x - ((M' + 1 + 1 : ℕ) : ℝ) - ((k + 1 + 1 : ℕ) : ℝ)) ^
                      (M' + 1 + 1 - (k + 1 + 1))) *
                  (∏ k ∈ Finset.range M',
                    (x - ((M' + 1 + 1 + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) ^ 2) =
                  ∏ k ∈ Finset.range M',
                    (x - ((M' + 1 + 1 + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) ^
                      (M' + 1 + 1 + 1 - (k + 1)) := by
                rw [← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl (fun k hk ↦ ?_)
                have hkM : k < M' := Finset.mem_range.mp hk
                have hb : x - ((M' + 1 + 1 : ℕ) : ℝ) - ((k + 1 + 1 : ℕ) : ℝ) =
                    x - ((M' + 1 + 1 + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) := by
                  push_cast; ring
                have hexp : (M' + 1 + 1 - (k + 1 + 1)) + 2 =
                    M' + 1 + 1 + 1 - (k + 1) := by omega
                rw [hb, ← pow_add, hexp]
              rw [Finset.prod_range_succ _ M']
              have hlast : (x - ((M' + 1 + 1 + 1 : ℕ) : ℝ) - ((M' + 1 : ℕ) : ℝ)) ^
                  (M' + 1 + 1 + 1 - (M' + 1)) =
                  (x - ((M' + 1 + 1 + 1 : ℕ) : ℝ) - ((M' + 1 : ℕ) : ℝ)) ^ 2 := by
                congr 1; omega
              rw [hlast, ← hshift]
              ring
          rw [Finset.prod_mul_distrib, h1]
        rw [hmerge, Finset.prod_range_succ _ M]
        have hpow_top : (x - ((M + 1 + 1 : ℕ) : ℝ)) ^ M * (x - ((M + 1 + 1 : ℕ) : ℝ)) ^ 2 =
            (x - ((M + 1 + 1 : ℕ) : ℝ)) ^ (M + 1 + 1) := by
          rw [← pow_add]
        have hlast1 : (x - ((M + 1 + 1 : ℕ) : ℝ) - ((M + 1 : ℕ) : ℝ)) ^
            (M + 1 + 1 - (M + 1)) =
            x - ((M + 1 : ℕ) : ℝ) - 1 - ((M + 1 : ℕ) : ℝ) := by
          have : M + 1 + 1 - (M + 1) = 1 := by omega
          rw [this, pow_one]
          push_cast; ring
        rw [hlast1, ← hpow_top]
        ring
      calc (∏ j ∈ Finset.range (M + 1), (x - ((j + 1 : ℕ) : ℝ)) ^ (j + 1)) *
            (x - ((M + 1 + 1 : ℕ) : ℝ)) ^ (M + 1 + 1) *
            ∏ j ∈ Finset.range (M + 1),
              (x - ((M + 1 + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) ^
                (M + 1 + 1 - (j + 1))
          = (∏ j ∈ Finset.range (M + 1), (x - ((j + 1 : ℕ) : ℝ)) ^ (j + 1)) *
              ((∏ j ∈ Finset.range M,
                (x - ((M + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) ^ (M + 1 - (j + 1))) *
                ((∏ j ∈ Finset.range (M + 1), (x - ((M + 1 : ℕ) : ℝ) - 1 - (j : ℝ))) *
                  (∏ k ∈ Finset.range (M + 1), (x - ((M + 1 : ℕ) : ℝ) - 1 - (k : ℝ)))) *
                (x - ((M + 1 : ℕ) : ℝ) - 1 - ((M + 1 : ℕ) : ℝ))) := by
            rw [hsq, mul_assoc]
        _ = (∏ j ∈ Finset.range (M + 1), (x - ((j + 1 : ℕ) : ℝ)) ^ (j + 1)) *
              (∏ j ∈ Finset.range M,
                (x - ((M + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) ^ (M + 1 - (j + 1))) *
              (∏ j ∈ Finset.range (M + 1), (x - ((M + 1 : ℕ) : ℝ) - 1 - (j : ℝ))) *
              ((∏ k ∈ Finset.range (M + 1), (x - ((M + 1 : ℕ) : ℝ) - 1 - (k : ℝ))) *
                (x - ((M + 1 : ℕ) : ℝ) - 1 - ((M + 1 : ℕ) : ℝ))) := by ring

/-- **Moment Formula as Ratio of Denominator Polynomials**: for $2M \le T$ and
$p > 2M - T - 1$,
$$\mathcal{M}_p(T, M) = \frac{D_M(T)}{D_M(T + p)}.$$ -/
theorem chordalProductMomentFormula_eq_chordalProductDenomPoly_div {M T : ℕ} (h2M : 2 * M ≤ T)
    {p : ℝ} (hp : 2 * (M : ℝ) - (T : ℝ) - 1 < p) :
    chordalProductMomentFormula M T p =
      chordalProductDenomPoly M (T : ℝ) / chordalProductDenomPoly M ((T : ℝ) + p) := by
  rw [chordalProductMomentFormula_eq_prod_rat h2M hp,
    chordalProductDenomPoly_eq_prod_range M (T : ℝ),
    chordalProductDenomPoly_eq_prod_range M ((T : ℝ) + p),
    Finset.prod_div_distrib]

/-! ### 2. Partial-Fraction Coefficients: Existence, Uniqueness, and General-$M$ PDF/CDF -/

/-- For $1 \le M$, the normalization constant $D_M(T)$ factors as
$$(T - M)^M \prod_{m=1}^{M-1} (T - m)^m (T - M - m)^{M - m}.$$ -/
theorem chordalProductDenomPoly_at_T_eq {M : ℕ} (hM : 1 ≤ M) (T : ℕ) :
    chordalProductDenomPoly M (T : ℝ) =
      ((T : ℝ) - (M : ℝ)) ^ M *
        ∏ m ∈ Finset.Icc 1 (M - 1),
          ((T : ℝ) - (m : ℝ)) ^ m * ((T : ℝ) - (M : ℝ) - (m : ℝ)) ^ (M - m) := by
  unfold chordalProductDenomPoly
  have hIcc : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : M ∉ Finset.Icc 1 (M - 1) := by
    simp only [Finset.mem_Icc, not_and]
    omega
  rw [hIcc, Finset.prod_insert hnotmem, mul_assoc, Finset.prod_mul_distrib]

/-- The general partial-fraction expression for the probability density function $f_M(x; T)$ of
the chordal product determinant for arbitrary $M$. -/
noncomputable def chordalProductPartialFractionPDF (M T : ℕ) (A B : ℕ → ℕ → ℝ) (x : ℝ) : ℝ :=
  chordalProductDenomPoly M (T : ℝ) *
    ((∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 m,
        A m l * (-1 : ℝ) ^ (l - 1) / ((l - 1).factorial : ℝ) *
          (x ^ (T - m - 1) * (Real.log x) ^ (l - 1))) +
     (∑ m ∈ Finset.Icc 1 (M - 1), ∑ l ∈ Finset.Icc 1 (M - m),
        B m l * (-1 : ℝ) ^ (l - 1) / ((l - 1).factorial : ℝ) *
          (x ^ (T - m - M - 1) * (Real.log x) ^ (l - 1))))

/-- Left-hand side polynomial of the $M^2$-coefficient linear system for partial fractions. -/
def chordalProductPartialFractionPolyLHS (M : ℕ) (A B : ℕ → ℕ → ℝ) (x : ℝ) : ℝ :=
  (∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 m,
      A m l * (x - (m : ℝ)) ^ (m - l) *
        (∏ i ∈ (Finset.Icc 1 M).erase m, (x - (i : ℝ)) ^ i) *
        (∏ i ∈ Finset.Icc 1 (M - 1), (x - (M : ℝ) - (i : ℝ)) ^ (M - i))) +
    (∑ m ∈ Finset.Icc 1 (M - 1), ∑ l ∈ Finset.Icc 1 (M - m),
      B m l * (x - (M : ℝ) - (m : ℝ)) ^ (M - m - l) *
        (∏ i ∈ Finset.Icc 1 M, (x - (i : ℝ)) ^ i) *
        (∏ i ∈ (Finset.Icc 1 (M - 1)).erase m, (x - (M : ℝ) - (i : ℝ)) ^ (M - i)))

private lemma continuous_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | cons a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma tendsto_finset_sum_fun {ι : Type*} (s : Finset ι) {l : Filter ℝ}
    {f : ι → ℝ → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | cons c s hc ih =>
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons c s hc, f i x) =
        fun x ↦ f c x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1, Finset.sum_cons]
    exact (hf c (Finset.mem_cons_self c s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Continuity of $x \mapsto \mathrm{chordalProductPartialFractionPDF}\ M\ T\ A\ B\ x$ on all of
$\mathbb{R}$ whenever $2M \le T$. -/
@[fun_prop]
theorem continuous_chordalProductPartialFractionPDF {M T : ℕ} (h2M : 2 * M ≤ T)
    (A B : ℕ → ℕ → ℝ) :
    Continuous (chordalProductPartialFractionPDF M T A B) := by
  unfold chordalProductPartialFractionPDF
  refine continuous_const.mul (Continuous.add ?_ ?_)
  · refine continuous_finset_sum_fun _ fun m hm ↦ continuous_finset_sum_fun _ fun l hl ↦ ?_
    have hm_le := (Finset.mem_Icc.mp hm).2
    have hl_le := (Finset.mem_Icc.mp hl).2
    have hle : l - 1 ≤ T - m - 1 := by omega
    exact continuous_const.mul (continuous_pow_mul_log_pow_of_le hle)
  · refine continuous_finset_sum_fun _ fun m hm ↦ continuous_finset_sum_fun _ fun l hl ↦ ?_
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hm_le := (Finset.mem_Icc.mp hm).2
    have hl_le := (Finset.mem_Icc.mp hl).2
    have hle : l - 1 ≤ T - m - M - 1 := by omega
    exact continuous_const.mul (continuous_pow_mul_log_pow_of_le hle)

/-- Multiplying the partial-fraction rational sum by $D_M(x)$ yields
`chordalProductPartialFractionPolyLHS M A B x`. -/
theorem chordalProductPartialFractionPolyLHS_eq_mul_denomPoly (M : ℕ) (A B : ℕ → ℕ → ℝ)
    {x : ℝ} (hA : ∀ m ∈ Finset.Icc 1 M, x - (m : ℝ) ≠ 0)
    (hB : ∀ m ∈ Finset.Icc 1 (M - 1), x - (M : ℝ) - (m : ℝ) ≠ 0) :
    chordalProductPartialFractionPolyLHS M A B x =
      chordalProductDenomPoly M x *
        ((∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 m, A m l / (x - (m : ℝ)) ^ l) +
         (∑ m ∈ Finset.Icc 1 (M - 1), ∑ l ∈ Finset.Icc 1 (M - m),
            B m l / (x - (M : ℝ) - (m : ℝ)) ^ l)) := by
  unfold chordalProductPartialFractionPolyLHS chordalProductDenomPoly
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun m hm ↦ ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l hl ↦ ?_)
    have hml : l ≤ m := (Finset.mem_Icc.mp hl).2
    have hsplit : (∏ i ∈ Finset.Icc 1 M, (x - (i : ℝ)) ^ i) =
        (x - (m : ℝ)) ^ m * ∏ i ∈ (Finset.Icc 1 M).erase m, (x - (i : ℝ)) ^ i :=
      (Finset.mul_prod_erase (Finset.Icc 1 M) (fun i ↦ (x - (i : ℝ)) ^ i) hm).symm
    have hpow : (x - (m : ℝ)) ^ m = (x - (m : ℝ)) ^ (m - l) * (x - (m : ℝ)) ^ l := by
      rw [← pow_add, Nat.sub_add_cancel hml]
    have hne : (x - (m : ℝ)) ^ l ≠ 0 := pow_ne_zero l (hA m hm)
    rw [hsplit, hpow]
    field_simp
  · refine Finset.sum_congr rfl (fun m hm ↦ ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l hl ↦ ?_)
    have hml : l ≤ M - m := (Finset.mem_Icc.mp hl).2
    have hsplit : (∏ i ∈ Finset.Icc 1 (M - 1), (x - (M : ℝ) - (i : ℝ)) ^ (M - i)) =
        (x - (M : ℝ) - (m : ℝ)) ^ (M - m) *
          ∏ i ∈ (Finset.Icc 1 (M - 1)).erase m, (x - (M : ℝ) - (i : ℝ)) ^ (M - i) :=
      (Finset.mul_prod_erase (Finset.Icc 1 (M - 1))
        (fun i ↦ (x - (M : ℝ) - (i : ℝ)) ^ (M - i)) hm).symm
    have hpow : (x - (M : ℝ) - (m : ℝ)) ^ (M - m) =
        (x - (M : ℝ) - (m : ℝ)) ^ (M - m - l) * (x - (M : ℝ) - (m : ℝ)) ^ l := by
      rw [← pow_add, Nat.sub_add_cancel hml]
    have hne : (x - (M : ℝ) - (m : ℝ)) ^ l ≠ 0 := pow_ne_zero l (hB m hm)
    rw [hsplit, hpow]
    field_simp

/-- The negative root family $r(j, k) = -(j + 1 + k)$ on $\mathrm{Fin}\ M \times \mathrm{Fin}\ M$
for the denominator polynomial $D_M(x)$. -/
def chordalProductRoots (M : ℕ) : Fin M × Fin M → ℝ :=
  fun p ↦ -((p.1.1 : ℝ) + 1 + (p.2.1 : ℝ))

private lemma chordalProductRoots_apply (M : ℕ) (p : Fin M × Fin M) :
    chordalProductRoots M p = -((p.1.1 + 1 + p.2.1 : ℕ) : ℝ) := by
  simp [chordalProductRoots]

private lemma prod_add_chordalProductRoots_eq_denomPoly (M : ℕ) (x : ℝ) :
    (∏ p : Fin M × Fin M, (x + chordalProductRoots M p)) = chordalProductDenomPoly M x := by
  rw [chordalProductDenomPoly_eq_prod_range, Fintype.prod_prod_type]
  rw [← Fin.prod_univ_eq_prod_range
    (fun j ↦ ∏ k ∈ Finset.range M, (x - (j : ℝ) - 1 - (k : ℝ))) M]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Fin.prod_univ_eq_prod_range (fun k ↦ x - (j.1 : ℝ) - 1 - (k : ℝ)) M]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp only [chordalProductRoots]
  ring

private lemma image_chordalProductRoots {M : ℕ} (hM : 1 ≤ M) :
    Finset.univ.image (chordalProductRoots M) =
      (Finset.Icc 1 (2 * M - 1)).image (fun c : ℕ ↦ -(c : ℝ)) := by
  ext ρ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨j, k, rfl⟩
    refine ⟨j.1 + 1 + k.1, ⟨by omega, by have := j.2; have := k.2; omega⟩, ?_⟩
    exact (chordalProductRoots_apply M (j, k)).symm
  · rintro ⟨c, ⟨hc1, hc2⟩, rfl⟩
    by_cases hcM : c ≤ M
    · refine ⟨⟨c - 1, by omega⟩, ⟨0, hM⟩, ?_⟩
      rw [chordalProductRoots_apply]
      congr 1
      exact_mod_cast (by omega : c - 1 + 1 + 0 = c)
    · refine ⟨⟨M - 1, by omega⟩, ⟨c - M, by omega⟩, ?_⟩
      rw [chordalProductRoots_apply]
      congr 1
      exact_mod_cast (by omega : M - 1 + 1 + (c - M) = c)

private lemma card_filter_chordalProductRoots_low {M : ℕ} {m : ℕ}
    (hm : m ∈ Finset.Icc 1 M) :
    (Finset.univ.filter fun p : Fin M × Fin M ↦ chordalProductRoots M p = -(m : ℝ)).card = m := by
  have hm1 := (Finset.mem_Icc.mp hm).1
  have hmM := (Finset.mem_Icc.mp hm).2
  refine (Finset.card_bij (s := Finset.range m)
    (t := Finset.univ.filter fun p : Fin M × Fin M ↦ chordalProductRoots M p = -(m : ℝ))
    (fun k hk ↦ (⟨k, by rw [Finset.mem_range] at hk; omega⟩,
      ⟨m - 1 - k, by rw [Finset.mem_range] at hk; omega⟩)) ?_ ?_ ?_).symm.trans
    (Finset.card_range m)
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [chordalProductRoots_apply]
    congr 1
    exact_mod_cast (by omega : k + 1 + (m - 1 - k) = m)
  · intro a₁ ha₁ a₂ ha₂ hij
    exact congrArg (Fin.val ∘ Prod.fst) hij
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hmem
    rw [Finset.mem_filter] at hmem
    have hneg : -((a + 1 + b : ℕ) : ℝ) = -(m : ℝ) := by
      rw [← chordalProductRoots_apply M (⟨a, ha⟩, ⟨b, hb⟩)]; exact hmem.2
    have hab : a + 1 + b = m := by exact_mod_cast neg_inj.mp hneg
    refine ⟨a, Finset.mem_range.mpr (by omega), ?_⟩
    exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))

private lemma card_filter_chordalProductRoots_high {M : ℕ} {m : ℕ}
    (hm : m ∈ Finset.Icc 1 (M - 1)) :
    (Finset.univ.filter fun p : Fin M × Fin M ↦
      chordalProductRoots M p = -((M + m : ℕ) : ℝ)).card = M - m := by
  have hm1 := (Finset.mem_Icc.mp hm).1
  have hmM := (Finset.mem_Icc.mp hm).2
  refine (Finset.card_bij (s := Finset.range (M - m))
    (t := Finset.univ.filter fun p : Fin M × Fin M ↦
      chordalProductRoots M p = -((M + m : ℕ) : ℝ))
    (fun k hk ↦ (⟨m + k, by rw [Finset.mem_range] at hk; omega⟩,
      ⟨M - 1 - k, by rw [Finset.mem_range] at hk; omega⟩)) ?_ ?_ ?_).symm.trans
    (Finset.card_range (M - m))
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [chordalProductRoots_apply]
    congr 1
    exact_mod_cast (by omega : m + k + 1 + (M - 1 - k) = M + m)
  · intro a₁ ha₁ a₂ ha₂ hij
    have := congrArg (Fin.val ∘ Prod.fst) hij
    dsimp at this
    omega
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hmem
    rw [Finset.mem_filter] at hmem
    have hneg : -((a + 1 + b : ℕ) : ℝ) = -((M + m : ℕ) : ℝ) := by
      rw [← chordalProductRoots_apply M (⟨a, ha⟩, ⟨b, hb⟩)]; exact hmem.2
    have hab : a + 1 + b = M + m := by exact_mod_cast neg_inj.mp hneg
    refine ⟨a - m, Finset.mem_range.mpr (by omega), ?_⟩
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

/-- Canonical $A_{m l}$ partial-fraction coefficients for arbitrary rank $M$, defined via
`TauCeti.Probability.hypoexponentialCoeff`. -/
noncomputable def chordalProductPartialFractionCoeffA (M m l : ℕ) : ℝ :=
  (∏ p : Fin M × Fin M, chordalProductRoots M p)⁻¹ *
    TauCeti.Probability.hypoexponentialCoeff (chordalProductRoots M) (-(m : ℝ)) l

/-- Canonical $B_{m l}$ partial-fraction coefficients for arbitrary rank $M$, defined via
`TauCeti.Probability.hypoexponentialCoeff`. -/
noncomputable def chordalProductPartialFractionCoeffB (M m l : ℕ) : ℝ :=
  (∏ p : Fin M × Fin M, chordalProductRoots M p)⁻¹ *
    TauCeti.Probability.hypoexponentialCoeff (chordalProductRoots M) (-((M + m : ℕ) : ℝ)) l

/-- **Existence of Partial-Fraction Coefficients**: for every $M \ge 1$, the canonical
coefficients `chordalProductPartialFractionCoeffA M` and `chordalProductPartialFractionCoeffB M`
solve the $M^2$-coefficient polynomial identity
`chordalProductPartialFractionPolyLHS M A B x = 1` for all $x \in \mathbb{R}$. -/
theorem chordalProductPartialFractionPolyLHS_coeffA_coeffB {M : ℕ} (hM : 1 ≤ M) (x : ℝ) :
    chordalProductPartialFractionPolyLHS M
      (chordalProductPartialFractionCoeffA M)
      (chordalProductPartialFractionCoeffB M) x = 1 := by
  let g : ℝ → ℝ := chordalProductPartialFractionPolyLHS M
    (chordalProductPartialFractionCoeffA M) (chordalProductPartialFractionCoeffB M)
  have hg_cont : Continuous g := by
    unfold g chordalProductPartialFractionPolyLHS
    fun_prop
  have hg_away : ∀ y : ℝ, (∀ c ∈ Finset.Icc 1 (2 * M - 1), y ≠ (c : ℝ)) → g y = 1 := by
    intro y hy
    have hA : ∀ m ∈ Finset.Icc 1 M, y - (m : ℝ) ≠ 0 := fun m hm ↦
      sub_ne_zero.mpr (hy m (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hm).1, by have := (Finset.mem_Icc.mp hm).2; omega⟩))
    have hB : ∀ m ∈ Finset.Icc 1 (M - 1), y - (M : ℝ) - (m : ℝ) ≠ 0 := fun m hm ↦ by
      have hm1 := (Finset.mem_Icc.mp hm).1
      have hmM := (Finset.mem_Icc.mp hm).2
      have hyne : y ≠ ((M + m : ℕ) : ℝ) := hy (M + m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      push_cast at hyne
      intro h0
      exact hyne (by linarith)
    have hD_ne : chordalProductDenomPoly M y ≠ 0 := by
      unfold chordalProductDenomPoly
      exact mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun m hm ↦ pow_ne_zero m (hA m hm))
        (Finset.prod_ne_zero_iff.mpr fun m hm ↦ pow_ne_zero (M - m) (hB m hm))
    have hz : ∀ p : Fin M × Fin M, y + algebraMap ℝ ℝ (chordalProductRoots M p) ≠ 0 := by
      intro p
      rw [chordalProductRoots_apply, Algebra.algebraMap_self, RingHom.id_apply]
      have hp1 : 1 ≤ p.1.1 + 1 + p.2.1 := by omega
      have hp2 : p.1.1 + 1 + p.2.1 ≤ 2 * M - 1 := by
        have := p.1.2; have := p.2.2; omega
      have hyne := hy (p.1.1 + 1 + p.2.1) (Finset.mem_Icc.mpr ⟨hp1, hp2⟩)
      exact fun h0 ↦ hyne (by linarith)
    have : Nonempty (Fin M × Fin M) := ⟨(⟨0, hM⟩, ⟨0, hM⟩)⟩
    have hpf := TauCeti.Probability.prod_div_add_eq_sum_hypoexponentialCoeff
      (K := ℝ) (chordalProductRoots M) hz
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hpf
    set R := ∏ p : Fin M × Fin M, chordalProductRoots M p
    have hR_ne : R ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ ↦ by
      rw [chordalProductRoots_apply]
      have hp_pos : (0 : ℝ) < ((p.1.1 + 1 + p.2.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
    have hpf_div : (1 / chordalProductDenomPoly M y) =
        R⁻¹ * ∑ ρ ∈ Finset.univ.image (chordalProductRoots M),
          ∑ l ∈ Finset.Icc 1
              (Finset.univ.filter fun p : Fin M × Fin M ↦ chordalProductRoots M p = ρ).card,
            TauCeti.Probability.hypoexponentialCoeff (chordalProductRoots M) ρ l / (y + ρ) ^ l := by
      have h1 : (∏ p : Fin M × Fin M, chordalProductRoots M p / (y + chordalProductRoots M p)) =
          R / chordalProductDenomPoly M y := by
        rw [Finset.prod_div_distrib, prod_add_chordalProductRoots_eq_denomPoly]
      rw [h1] at hpf
      calc (1 / chordalProductDenomPoly M y)
          = R⁻¹ * (R / chordalProductDenomPoly M y) := by field_simp
        _ = R⁻¹ * _ := by rw [hpf]
    have hsum_split :
        R⁻¹ * ∑ ρ ∈ Finset.univ.image (chordalProductRoots M),
          ∑ l ∈ Finset.Icc 1
              (Finset.univ.filter fun p : Fin M × Fin M ↦ chordalProductRoots M p = ρ).card,
            TauCeti.Probability.hypoexponentialCoeff (chordalProductRoots M) ρ l / (y + ρ) ^ l =
          (∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 m,
            chordalProductPartialFractionCoeffA M m l / (y - (m : ℝ)) ^ l) +
          (∑ m ∈ Finset.Icc 1 (M - 1), ∑ l ∈ Finset.Icc 1 (M - m),
            chordalProductPartialFractionCoeffB M m l / (y - (M : ℝ) - (m : ℝ)) ^ l) := by
      rw [image_chordalProductRoots hM, Finset.sum_image (by
        intro a _ b _ hab
        exact_mod_cast neg_inj.mp hab)]
      have hunion : Finset.Icc 1 (2 * M - 1) =
          Finset.Icc 1 M ∪ (Finset.Icc 1 (M - 1)).image (fun m ↦ M + m) := by
        ext c
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hc1, hc2⟩
          by_cases hcM : c ≤ M
          · left; exact ⟨hc1, hcM⟩
          · right; exact ⟨c - M, ⟨by omega, by omega⟩, by omega⟩
        · rintro (⟨hc1, hc2⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩) <;> omega
      have hdisj : Disjoint (Finset.Icc 1 M)
          ((Finset.Icc 1 (M - 1)).image (fun m ↦ M + m)) := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        rw [Finset.mem_Icc] at hc1
        rw [Finset.mem_image] at hc2
        obtain ⟨m, hm, rfl⟩ := hc2
        rw [Finset.mem_Icc] at hm
        omega
      rw [hunion, Finset.sum_union hdisj, mul_add, Finset.mul_sum, Finset.mul_sum,
        Finset.sum_image (by intro a _ b _ hab; dsimp at hab; omega)]
      congr 1
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [card_filter_chordalProductRoots_low hm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        unfold chordalProductPartialFractionCoeffA
        simp only [R, sub_eq_add_neg, mul_div_assoc]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [card_filter_chordalProductRoots_high hm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        unfold chordalProductPartialFractionCoeffB
        have hsub : y + -((M + m : ℕ) : ℝ) = y - (M : ℝ) - (m : ℝ) := by
          push_cast; ring
        rw [hsub, mul_div_assoc]
    dsimp only [g]
    rw [chordalProductPartialFractionPolyLHS_eq_mul_denomPoly M _ _ hA hB, ← hsum_split,
      ← hpf_div, mul_one_div_cancel hD_ne]
  have hfreq : ∀ᶠ n : ℕ in atTop,
      ∀ c ∈ Finset.Icc 1 (2 * M - 1), x + 1 / ((n : ℝ) + 1) ≠ (c : ℝ) := by
    have hfin : ∀ c ∈ Finset.Icc 1 (2 * M - 1),
        ∀ᶠ n : ℕ in atTop, x + 1 / ((n : ℝ) + 1) ≠ (c : ℝ) := by
      intro c _
      by_cases hxc : x = (c : ℝ)
      · exact Eventually.of_forall fun n ↦ by
          rw [hxc]
          intro h0
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      · have htend : Tendsto (fun n : ℕ ↦ x + 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
          simpa using tendsto_const_nhds.add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact htend.eventually_ne hxc
    exact (Finset.eventually_all (Finset.Icc 1 (2 * M - 1))).mpr hfin
  have hg_ev : (fun n : ℕ ↦ g (x + 1 / ((n : ℝ) + 1))) =ᶠ[atTop] fun _ ↦ (1 : ℝ) :=
    hfreq.mono fun n hn ↦ hg_away (x + 1 / ((n : ℝ) + 1)) hn
  have htend_seq : Tendsto (fun n : ℕ ↦ x + 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htend_g : Tendsto (fun n : ℕ ↦ g (x + 1 / ((n : ℝ) + 1))) atTop (𝓝 (g x)) :=
    hg_cont.continuousAt.tendsto.comp htend_seq
  change g x = 1
  exact tendsto_nhds_unique (htend_g.congr' hg_ev) tendsto_const_nhds

private lemma chordalProductPartialFractionPolyLHS_sub (M : ℕ) (A₁ B₁ A₂ B₂ : ℕ → ℕ → ℝ)
    (x : ℝ) :
    chordalProductPartialFractionPolyLHS M (fun m l ↦ A₁ m l - A₂ m l)
        (fun m l ↦ B₁ m l - B₂ m l) x =
      chordalProductPartialFractionPolyLHS M A₁ B₁ x -
        chordalProductPartialFractionPolyLHS M A₂ B₂ x := by
  unfold chordalProductPartialFractionPolyLHS
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

private lemma chordalProductPartialFractionCoeffs_eq_zero_of_polyLHS_eq_zero {M : ℕ}
    {A B : ℕ → ℕ → ℝ} (hzero : ∀ x : ℝ, chordalProductPartialFractionPolyLHS M A B x = 0) :
    (∀ m ∈ Finset.Icc 1 M, ∀ l ∈ Finset.Icc 1 m, A m l = 0) ∧
      (∀ m ∈ Finset.Icc 1 (M - 1), ∀ l ∈ Finset.Icc 1 (M - m), B m l = 0) := by
  let mult : ℕ → ℕ := fun c ↦ if c ≤ M then c else 2 * M - c
  let coeff : ℕ → ℕ → ℝ := fun c l ↦ if c ≤ M then A c l else B (c - M) l
  have hsum_eq : ∀ y : ℝ,
      (∀ c ∈ Finset.Icc 1 (2 * M - 1), y ≠ (c : ℝ)) →
      ∑ c ∈ Finset.Icc 1 (2 * M - 1), ∑ l ∈ Finset.Icc 1 (mult c),
          coeff c l / (y - (c : ℝ)) ^ l = 0 := by
    intro y hy
    have hA : ∀ m ∈ Finset.Icc 1 M, y - (m : ℝ) ≠ 0 := fun m hm ↦
      sub_ne_zero.mpr (hy m (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hm).1, by have := (Finset.mem_Icc.mp hm).2; omega⟩))
    have hB : ∀ m ∈ Finset.Icc 1 (M - 1), y - (M : ℝ) - (m : ℝ) ≠ 0 := fun m hm ↦ by
      have hm1 := (Finset.mem_Icc.mp hm).1
      have hmM := (Finset.mem_Icc.mp hm).2
      have hyne : y ≠ ((M + m : ℕ) : ℝ) := hy (M + m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      push_cast at hyne
      intro h0
      exact hyne (by linarith)
    have hD_ne : chordalProductDenomPoly M y ≠ 0 := by
      unfold chordalProductDenomPoly
      exact mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun m hm ↦ pow_ne_zero m (hA m hm))
        (Finset.prod_ne_zero_iff.mpr fun m hm ↦ pow_ne_zero (M - m) (hB m hm))
    have hmul0 := chordalProductPartialFractionPolyLHS_eq_mul_denomPoly M A B hA hB
    rw [hzero y] at hmul0
    have hrat0 :
        (∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 m, A m l / (y - (m : ℝ)) ^ l) +
        (∑ m ∈ Finset.Icc 1 (M - 1), ∑ l ∈ Finset.Icc 1 (M - m),
          B m l / (y - (M : ℝ) - (m : ℝ)) ^ l) = 0 :=
      (mul_eq_zero.mp hmul0.symm).resolve_left hD_ne
    have hreidx :
        ∑ c ∈ Finset.Icc 1 (2 * M - 1), ∑ l ∈ Finset.Icc 1 (mult c),
            coeff c l / (y - (c : ℝ)) ^ l =
          (∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 m, A m l / (y - (m : ℝ)) ^ l) +
          (∑ m ∈ Finset.Icc 1 (M - 1), ∑ l ∈ Finset.Icc 1 (M - m),
            B m l / (y - (M : ℝ) - (m : ℝ)) ^ l) := by
      rcases eq_zero_or_pos M with rfl | hM
      · simp
      · have hunion : Finset.Icc 1 (2 * M - 1) =
            Finset.Icc 1 M ∪ (Finset.Icc 1 (M - 1)).image (fun m ↦ M + m) := by
          ext c
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨hc1, hc2⟩
            by_cases hcM : c ≤ M
            · left; exact ⟨hc1, hcM⟩
            · right; exact ⟨c - M, ⟨by omega, by omega⟩, by omega⟩
          · rintro (⟨hc1, hc2⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩) <;> omega
        have hdisj : Disjoint (Finset.Icc 1 M)
            ((Finset.Icc 1 (M - 1)).image (fun m ↦ M + m)) := by
          rw [Finset.disjoint_left]
          intro c hc1 hc2
          rw [Finset.mem_Icc] at hc1
          rw [Finset.mem_image] at hc2
          obtain ⟨m, hm, rfl⟩ := hc2
          rw [Finset.mem_Icc] at hm
          omega
        rw [hunion, Finset.sum_union hdisj, Finset.sum_image (by
          intro a _ b _ hab; dsimp at hab; omega)]
        congr 1
        · refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmM := (Finset.mem_Icc.mp hm).2
          simp [mult, coeff, hmM]
        · refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm1 := (Finset.mem_Icc.mp hm).1
          have hnot : ¬ (M + m ≤ M) := by omega
          have hmult : mult (M + m) = M - m := by simp [mult, hnot]; omega
          have hcoeff : ∀ l, coeff (M + m) l = B m l := fun l ↦ by simp [coeff, hnot]
          rw [hmult]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hcoeff l]
          congr 2
          push_cast; ring
    exact hreidx.trans hrat0
  have hcoeff_zero : ∀ c₀ ∈ Finset.Icc 1 (2 * M - 1),
      ∀ l ∈ Finset.Icc 1 (mult c₀), coeff c₀ l = 0 := by
    intro c₀ hc₀
    by_contra! hne
    let S₀ : Finset ℕ := (Finset.Icc 1 (mult c₀)).filter (fun l ↦ coeff c₀ l ≠ 0)
    have hS₀_ne : S₀.Nonempty := by
      obtain ⟨l, hl, hln⟩ := hne
      exact ⟨l, Finset.mem_filter.mpr ⟨hl, hln⟩⟩
    let l₀ : ℕ := S₀.max' hS₀_ne
    have hl₀_S₀ : l₀ ∈ S₀ := Finset.max'_mem S₀ hS₀_ne
    have hl₀_mem : l₀ ∈ Finset.Icc 1 (mult c₀) := (Finset.mem_filter.mp hl₀_S₀).1
    have hl₀_pos : 1 ≤ l₀ := (Finset.mem_Icc.mp hl₀_mem).1
    have hl₀_ne : coeff c₀ l₀ ≠ 0 := (Finset.mem_filter.mp hl₀_S₀).2
    have hcoeff_gt : ∀ l ∈ (Finset.Icc 1 (mult c₀)).erase l₀,
        l₀ < l → coeff c₀ l = 0 := by
      intro l hl hgt
      by_contra hnz
      have hl_S₀ : l ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hl, hnz⟩
      exact absurd (Finset.le_max' S₀ l hl_S₀) (not_le.mpr hgt)
    let rest : ℝ → ℝ := fun y ↦
      (∑ l ∈ (Finset.Icc 1 (mult c₀)).erase l₀,
        coeff c₀ l * ((y - (c₀ : ℝ)) ^ l₀ / (y - (c₀ : ℝ)) ^ l)) +
      (y - (c₀ : ℝ)) ^ l₀ *
        ∑ c ∈ (Finset.Icc 1 (2 * M - 1)).erase c₀, ∑ l ∈ Finset.Icc 1 (mult c),
          coeff c l / (y - (c : ℝ)) ^ l
    have hev_eq : ∀ᶠ y in 𝓝[≠] (c₀ : ℝ), coeff c₀ l₀ + rest y = 0 := by
      have hmem : Metric.ball (c₀ : ℝ) (1 / 2) ∩ ({(c₀ : ℝ)}ᶜ : Set ℝ) ∈ 𝓝[≠] (c₀ : ℝ) :=
        Filter.inter_mem
          (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2)))
          self_mem_nhdsWithin
      refine Filter.eventually_of_mem hmem fun y ⟨hy_ball, hy_ne⟩ ↦ ?_
      have hy_diff : y - (c₀ : ℝ) ≠ 0 := sub_ne_zero.mpr hy_ne
      have hy_avoid : ∀ c ∈ Finset.Icc 1 (2 * M - 1), y ≠ (c : ℝ) := by
        intro c _ hceq
        by_cases hcc₀ : c = c₀
        · exact hy_ne (hceq.trans (congrArg Nat.cast hcc₀))
        · have hdist : |(c : ℝ) - (c₀ : ℝ)| < 1 / 2 := by
            have := Metric.mem_ball.mp hy_ball
            rwa [Real.dist_eq, hceq] at this
          have hge1 : (1 : ℝ) ≤ |(c : ℝ) - (c₀ : ℝ)| := by
            rcases lt_or_gt_of_ne hcc₀ with hlt | hgt
            · have : (c : ℝ) + 1 ≤ (c₀ : ℝ) := by exact_mod_cast hlt
              rw [abs_of_neg (by linarith)]; linarith
            · have : (c₀ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hgt
              rw [abs_of_nonneg (by linarith)]; linarith
          linarith
      have h0 := congrArg (fun z ↦ (y - (c₀ : ℝ)) ^ l₀ * z) (hsum_eq y hy_avoid)
      rw [mul_zero, Finset.mul_sum, ← Finset.add_sum_erase _ _ hc₀, Finset.mul_sum,
        ← Finset.add_sum_erase _ _ hl₀_mem] at h0
      have hdiag : (y - (c₀ : ℝ)) ^ l₀ * (coeff c₀ l₀ / (y - (c₀ : ℝ)) ^ l₀) =
          coeff c₀ l₀ := by
        have hpow_ne : (y - (c₀ : ℝ)) ^ l₀ ≠ 0 := pow_ne_zero l₀ hy_diff
        field_simp
      have hsub_term : ∀ l ∈ (Finset.Icc 1 (mult c₀)).erase l₀,
          (y - (c₀ : ℝ)) ^ l₀ * (coeff c₀ l / (y - (c₀ : ℝ)) ^ l) =
            coeff c₀ l * ((y - (c₀ : ℝ)) ^ l₀ / (y - (c₀ : ℝ)) ^ l) := fun l _ ↦ by ring
      rw [hdiag, Finset.sum_congr rfl hsub_term, ← Finset.mul_sum] at h0
      simpa [rest, add_assoc] using h0
    have htend_rest : Tendsto rest (𝓝[≠] (c₀ : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ ↦ ∑ l ∈ (Finset.Icc 1 (mult c₀)).erase l₀,
            coeff c₀ l * ((y - (c₀ : ℝ)) ^ l₀ / (y - (c₀ : ℝ)) ^ l))
          (𝓝[≠] (c₀ : ℝ)) (𝓝 0) := by
        have hzero_sum : (0 : ℝ) = ∑ _l ∈ (Finset.Icc 1 (mult c₀)).erase l₀, (0 : ℝ) := by simp
        rw [hzero_sum]
        refine tendsto_finset_sum_fun _ fun l hl ↦ ?_
        by_cases hgt : l₀ < l
        · have hcz := hcoeff_gt l hl hgt
          simp [hcz]
        · have hne_l : l ≠ l₀ := (Finset.mem_erase.mp hl).1
          have hlt : l < l₀ := lt_of_le_of_ne (not_lt.mp hgt) hne_l
          have hpow_ev : (fun y : ℝ ↦ coeff c₀ l * ((y - (c₀ : ℝ)) ^ l₀ / (y - (c₀ : ℝ)) ^ l))
              =ᶠ[𝓝[≠] (c₀ : ℝ)] fun y ↦ coeff c₀ l * (y - (c₀ : ℝ)) ^ (l₀ - l) := by
            filter_upwards [self_mem_nhdsWithin] with y hy
            have hy_diff : y - (c₀ : ℝ) ≠ 0 := sub_ne_zero.mpr hy
            have hexp : l₀ = (l₀ - l) + l := (Nat.sub_add_cancel hlt.le).symm
            conv_lhs => rw [hexp, pow_add]
            rw [mul_div_cancel_right₀ _ (pow_ne_zero l hy_diff)]
          have ht : Tendsto (fun y : ℝ ↦ coeff c₀ l * (y - (c₀ : ℝ)) ^ (l₀ - l))
              (𝓝[≠] (c₀ : ℝ)) (𝓝 0) := by
            have hcont : Continuous fun y : ℝ ↦ coeff c₀ l * (y - (c₀ : ℝ)) ^ (l₀ - l) := by
              fun_prop
            have hval : coeff c₀ l * ((c₀ : ℝ) - (c₀ : ℝ)) ^ (l₀ - l) = 0 := by
              rw [sub_self, zero_pow (by omega), mul_zero]
            have ht0 := (hcont.continuousAt (x := (c₀ : ℝ))).tendsto.mono_left
              (nhdsWithin_le_nhds (s := ({(c₀ : ℝ)}ᶜ : Set ℝ)))
            rwa [hval] at ht0
          exact ht.congr' hpow_ev.symm
      have h2 : Tendsto (fun y : ℝ ↦ (y - (c₀ : ℝ)) ^ l₀ *
            ∑ c ∈ (Finset.Icc 1 (2 * M - 1)).erase c₀, ∑ l ∈ Finset.Icc 1 (mult c),
              coeff c l / (y - (c : ℝ)) ^ l)
          (𝓝[≠] (c₀ : ℝ)) (𝓝 0) := by
        have ht_lead : Tendsto (fun y : ℝ ↦ (y - (c₀ : ℝ)) ^ l₀) (𝓝[≠] (c₀ : ℝ)) (𝓝 0) := by
          have hcont : Continuous fun y : ℝ ↦ (y - (c₀ : ℝ)) ^ l₀ := by fun_prop
          have hval : ((c₀ : ℝ) - (c₀ : ℝ)) ^ l₀ = 0 := by
            rw [sub_self, zero_pow (by omega)]
          have ht0 := (hcont.continuousAt (x := (c₀ : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := ({(c₀ : ℝ)}ᶜ : Set ℝ)))
          rwa [hval] at ht0
        have ht_sum : Tendsto (fun y : ℝ ↦
              ∑ c ∈ (Finset.Icc 1 (2 * M - 1)).erase c₀, ∑ l ∈ Finset.Icc 1 (mult c),
                coeff c l / (y - (c : ℝ)) ^ l)
            (𝓝[≠] (c₀ : ℝ))
            (𝓝 (∑ c ∈ (Finset.Icc 1 (2 * M - 1)).erase c₀, ∑ l ∈ Finset.Icc 1 (mult c),
              coeff c l / ((c₀ : ℝ) - (c : ℝ)) ^ l)) := by
          refine tendsto_finset_sum_fun _ fun c hc ↦ tendsto_finset_sum_fun _ fun l _ ↦ ?_
          have hne_c : c ≠ c₀ := (Finset.mem_erase.mp hc).1
          have hden : ((c₀ : ℝ) - (c : ℝ)) ^ l ≠ 0 := pow_ne_zero l (sub_ne_zero.mpr (by
            exact_mod_cast hne_c.symm))
          have hcont : Continuous fun y : ℝ ↦ (y - (c : ℝ)) ^ l := by fun_prop
          exact tendsto_const_nhds.div
            ((hcont.continuousAt (x := (c₀ : ℝ))).tendsto.mono_left
              (nhdsWithin_le_nhds (s := ({(c₀ : ℝ)}ᶜ : Set ℝ))))
            hden
        simpa using ht_lead.mul ht_sum
      simpa [rest] using h1.add h2
    have htend_lhs : Tendsto (fun y : ℝ ↦ coeff c₀ l₀ + rest y)
        (𝓝[≠] (c₀ : ℝ)) (𝓝 (coeff c₀ l₀)) := by
      simpa using tendsto_const_nhds.add htend_rest
    have htend_zero : Tendsto (fun y : ℝ ↦ coeff c₀ l₀ + rest y) (𝓝[≠] (c₀ : ℝ)) (𝓝 0) :=
      (tendsto_const_nhds (x := (0 : ℝ))).congr' (hev_eq.mono fun _ hy ↦ hy.symm)
    exact hl₀_ne (tendsto_nhds_unique htend_lhs htend_zero)
  refine ⟨fun m hm l hl ↦ ?_, fun m hm l hl ↦ ?_⟩
  · have hm1 := (Finset.mem_Icc.mp hm).1
    have hmM := (Finset.mem_Icc.mp hm).2
    have hc : m ∈ Finset.Icc 1 (2 * M - 1) := Finset.mem_Icc.mpr ⟨hm1, by omega⟩
    have hmult : l ∈ Finset.Icc 1 (mult m) := by simpa [mult, hmM] using hl
    simpa [coeff, hmM] using hcoeff_zero m hc l hmult
  · have hm1 := (Finset.mem_Icc.mp hm).1
    have hmM := (Finset.mem_Icc.mp hm).2
    have hc : M + m ∈ Finset.Icc 1 (2 * M - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hnot : ¬ (M + m ≤ M) := by omega
    have hmult : l ∈ Finset.Icc 1 (mult (M + m)) := by
      have h1 : mult (M + m) = M - m := by simp [mult, hnot]; omega
      rwa [h1]
    simpa [coeff, hnot] using hcoeff_zero (M + m) hc l hmult

/-- **Uniqueness of Partial-Fraction Coefficients**: any two solutions `(A₁, B₁)` and `(A₂, B₂)`
of the $M^2$-coefficient polynomial identity `chordalProductPartialFractionPolyLHS M A B x = 1`
agree on every index $1 \le l \le m \le M$ and $1 \le l \le M - m$ ($1 \le m \le M - 1$). -/
theorem chordalProductPartialFractionPolyLHS_coeffs_unique {M : ℕ}
    {A₁ B₁ A₂ B₂ : ℕ → ℕ → ℝ}
    (h₁ : ∀ x : ℝ, chordalProductPartialFractionPolyLHS M A₁ B₁ x = 1)
    (h₂ : ∀ x : ℝ, chordalProductPartialFractionPolyLHS M A₂ B₂ x = 1) :
    (∀ m ∈ Finset.Icc 1 M, ∀ l ∈ Finset.Icc 1 m, A₁ m l = A₂ m l) ∧
      (∀ m ∈ Finset.Icc 1 (M - 1), ∀ l ∈ Finset.Icc 1 (M - m), B₁ m l = B₂ m l) := by
  have hzero : ∀ x : ℝ, chordalProductPartialFractionPolyLHS M
      (fun m l ↦ A₁ m l - A₂ m l) (fun m l ↦ B₁ m l - B₂ m l) x = 0 := fun x ↦ by
    rw [chordalProductPartialFractionPolyLHS_sub, h₁ x, h₂ x, sub_self]
  obtain ⟨hA, hB⟩ := chordalProductPartialFractionCoeffs_eq_zero_of_polyLHS_eq_zero hzero
  exact ⟨fun m hm l hl ↦ sub_eq_zero.mp (hA m hm l hl),
    fun m hm l hl ↦ sub_eq_zero.mp (hB m hm l hl)⟩

/-- Any two solutions `(A₁, B₁)` and `(A₂, B₂)` to the $M^2$-coefficient polynomial identity induce
the exact same PDF `chordalProductPartialFractionPDF M T A B`. -/
theorem chordalProductPartialFractionPDF_eq_of_polyLHS {M T : ℕ}
    {A₁ B₁ A₂ B₂ : ℕ → ℕ → ℝ}
    (h₁ : ∀ x : ℝ, chordalProductPartialFractionPolyLHS M A₁ B₁ x = 1)
    (h₂ : ∀ x : ℝ, chordalProductPartialFractionPolyLHS M A₂ B₂ x = 1) :
    chordalProductPartialFractionPDF M T A₁ B₁ = chordalProductPartialFractionPDF M T A₂ B₂ := by
  obtain ⟨hA, hB⟩ := chordalProductPartialFractionPolyLHS_coeffs_unique h₁ h₂
  ext x
  unfold chordalProductPartialFractionPDF
  congr 2
  · refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun l hl ↦ ?_
    rw [hA m hm l hl]
  · refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun l hl ↦ ?_
    rw [hB m hm l hl]

/-- Existence and uniqueness of the $M^2$ partial-fraction coefficients for all $M \ge 1$. -/
theorem existsUnique_chordalProductPartialFractionCoeffs {M : ℕ} (hM : 1 ≤ M) :
    ∃ A B : ℕ → ℕ → ℝ,
      (∀ x : ℝ, chordalProductPartialFractionPolyLHS M A B x = 1) ∧
      ∀ A' B' : ℕ → ℕ → ℝ,
        (∀ x : ℝ, chordalProductPartialFractionPolyLHS M A' B' x = 1) →
        (∀ m ∈ Finset.Icc 1 M, ∀ l ∈ Finset.Icc 1 m, A' m l = A m l) ∧
        (∀ m ∈ Finset.Icc 1 (M - 1), ∀ l ∈ Finset.Icc 1 (M - m), B' m l = B m l) :=
  ⟨chordalProductPartialFractionCoeffA M, chordalProductPartialFractionCoeffB M,
    chordalProductPartialFractionPolyLHS_coeffA_coeffB hM, fun _ _ h' ↦
    chordalProductPartialFractionPolyLHS_coeffs_unique h'
      (chordalProductPartialFractionPolyLHS_coeffA_coeffB hM)⟩

/-- Each logarithmic basis integral
$\int_0^1 x^p \frac{(-1)^{l-1}}{(l-1)!} x^{T - k - 1} (\log x)^{l-1} \, dx$ evaluates to
$\frac{1}{(T + p - k)^l}$. -/
lemma integral_pow_mul_log_partialFraction_term {T p k l : ℕ} (hk : k + 1 ≤ T) (hl : 1 ≤ l) :
    (∫ x in (0 : ℝ)..1,
      (-1 : ℝ) ^ (l - 1) / ((l - 1).factorial : ℝ) *
        (x ^ p * (x ^ (T - k - 1) * (Real.log x) ^ (l - 1)))) =
      1 / ((T : ℝ) + (p : ℝ) - (k : ℝ)) ^ l := by
  have hpow : (fun x : ℝ ↦ x ^ p * (x ^ (T - k - 1) * (Real.log x) ^ (l - 1))) =
      (fun x : ℝ ↦ x ^ (p + (T - k - 1)) * (Real.log x) ^ (l - 1)) := by
    ext x
    rw [pow_add, mul_assoc]
  rw [intervalIntegral.integral_const_mul, hpow, integral_pow_mul_log_pow_eq]
  have hl_eq : l - 1 + 1 = l := Nat.sub_add_cancel hl
  have hTk : ((p + (T - k - 1) : ℕ) : ℝ) + 1 = (T : ℝ) + (p : ℝ) - (k : ℝ) := by
    have hnat : (p + (T - k - 1)) + 1 + k = T + p := by omega
    have hcast : (((p + (T - k - 1)) + 1 + k : ℕ) : ℝ) = ((T + p : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    push_cast at hcast ⊢
    linarith
  rw [hTk, hl_eq]
  have hfac : ((l - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l - 1))
  have hsq : (-1 : ℝ) ^ (l - 1) * (-1 : ℝ) ^ (l - 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc (-1 : ℝ) ^ (l - 1) / ((l - 1).factorial : ℝ) *
        ((-1 : ℝ) ^ (l - 1) * ((l - 1).factorial : ℝ) / ((T : ℝ) + (p : ℝ) - (k : ℝ)) ^ l)
      = ((-1 : ℝ) ^ (l - 1) * (-1 : ℝ) ^ (l - 1)) *
          (((l - 1).factorial : ℝ) / ((l - 1).factorial : ℝ)) /
          ((T : ℝ) + (p : ℝ) - (k : ℝ)) ^ l := by ring
    _ = 1 / ((T : ℝ) + (p : ℝ) - (k : ℝ)) ^ l := by
        rw [hsq, div_self hfac, one_mul]

/-- **General Partial-Fraction Moment Identity**: for $2M \le T$ and any integer
$p \in \mathbb{N}$, integrating $x^p f_M(x; T)$ over $[0, 1]$ recovers the partial-fraction
expansion of the moment function:
$$\int_0^1 x^p f_M(x; T) \, dx = D_M(T) \left(
  \sum_{m=1}^M \sum_{l=1}^m \frac{A_{ml}}{(T + p - m)^l} +
  \sum_{m=1}^{M-1} \sum_{l=1}^{M-m} \frac{B_{ml}}{(T + p - M - m)^l}\right).$$ -/
theorem integral_pow_mul_chordalProductPartialFractionPDF_eq {M T : ℕ} (h2M : 2 * M ≤ T)
    (A B : ℕ → ℕ → ℝ) (p : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ p * chordalProductPartialFractionPDF M T A B x) =
      chordalProductDenomPoly M (T : ℝ) *
        ((∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 m,
            A m l / ((T : ℝ) + (p : ℝ) - (m : ℝ)) ^ l) +
         (∑ m ∈ Finset.Icc 1 (M - 1), ∑ l ∈ Finset.Icc 1 (M - m),
            B m l / ((T : ℝ) + (p : ℝ) - (M : ℝ) - (m : ℝ)) ^ l)) := by
  have hterm_int : ∀ (k l : ℕ) (c : ℝ),
      IntervalIntegrable
        (fun x : ℝ ↦ c * ((-1 : ℝ) ^ (l - 1) / ((l - 1).factorial : ℝ) *
          (x ^ p * (x ^ (T - k - 1) * (Real.log x) ^ (l - 1))))) volume 0 1 := by
    intro k l c
    have hpow : (fun x : ℝ ↦ c * ((-1 : ℝ) ^ (l - 1) / ((l - 1).factorial : ℝ) *
        (x ^ p * (x ^ (T - k - 1) * (Real.log x) ^ (l - 1))))) =
        fun x : ℝ ↦ (c * ((-1 : ℝ) ^ (l - 1) / ((l - 1).factorial : ℝ))) *
          (x ^ (p + (T - k - 1)) * (Real.log x) ^ (l - 1)) := by
      ext x
      rw [pow_add]
      ring
    rw [hpow]
    exact (intervalIntegrable_pow_mul_log_pow (p + (T - k - 1)) (l - 1)).const_mul _
  have hfun : (fun x : ℝ ↦ x ^ p * chordalProductPartialFractionPDF M T A B x) =
      fun x : ℝ ↦ chordalProductDenomPoly M (T : ℝ) *
        ((∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 m,
            A m l * ((-1 : ℝ) ^ (l - 1) / ((l - 1).factorial : ℝ) *
              (x ^ p * (x ^ (T - m - 1) * (Real.log x) ^ (l - 1))))) +
         (∑ m ∈ Finset.Icc 1 (M - 1), ∑ l ∈ Finset.Icc 1 (M - m),
            B m l * ((-1 : ℝ) ^ (l - 1) / ((l - 1).factorial : ℝ) *
              (x ^ p * (x ^ (T - (M + m) - 1) * (Real.log x) ^ (l - 1)))))) := by
    ext x
    unfold chordalProductPartialFractionPDF
    have hsub : ∀ m, T - m - M - 1 = T - (M + m) - 1 := fun m ↦ by omega
    simp only [hsub]
    rw [mul_left_comm (x ^ p), mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 2
    · refine Finset.sum_congr rfl (fun m _ ↦ ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ ↦ by ring)
    · refine Finset.sum_congr rfl (fun m _ ↦ ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ ↦ by ring)
  have hintA : IntervalIntegrable
      (fun x : ℝ ↦ ∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 m,
        A m l * ((-1 : ℝ) ^ (l - 1) / ((l - 1).factorial : ℝ) *
          (x ^ p * (x ^ (T - m - 1) * (Real.log x) ^ (l - 1))))) volume 0 1 :=
    intervalIntegrable_finset_sum_fun _ (fun m _ ↦
      intervalIntegrable_finset_sum_fun _ (fun l _ ↦ hterm_int m l (A m l)))
  have hintB : IntervalIntegrable
      (fun x : ℝ ↦ ∑ m ∈ Finset.Icc 1 (M - 1), ∑ l ∈ Finset.Icc 1 (M - m),
        B m l * ((-1 : ℝ) ^ (l - 1) / ((l - 1).factorial : ℝ) *
          (x ^ p * (x ^ (T - (M + m) - 1) * (Real.log x) ^ (l - 1))))) volume 0 1 :=
    intervalIntegrable_finset_sum_fun _ (fun m _ ↦
      intervalIntegrable_finset_sum_fun _ (fun l _ ↦ hterm_int (M + m) l (B m l)))
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hintA hintB]
  congr 1; congr 1
  · rw [intervalIntegral_finset_sum_fun _ (fun m _ ↦
      intervalIntegrable_finset_sum_fun _ (fun l _ ↦ hterm_int m l (A m l)))]
    refine Finset.sum_congr rfl (fun m hm ↦ ?_)
    rw [intervalIntegral_finset_sum_fun _ (fun l _ ↦ hterm_int m l (A m l))]
    refine Finset.sum_congr rfl (fun l hl ↦ ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hmT : m + 1 ≤ T := by omega
    rw [intervalIntegral.integral_const_mul,
      integral_pow_mul_log_partialFraction_term hmT hl1, mul_one_div]
  · rw [intervalIntegral_finset_sum_fun _ (fun m _ ↦
      intervalIntegrable_finset_sum_fun _ (fun l _ ↦ hterm_int (M + m) l (B m l)))]
    refine Finset.sum_congr rfl (fun m hm ↦ ?_)
    rw [intervalIntegral_finset_sum_fun _ (fun l _ ↦ hterm_int (M + m) l (B m l))]
    refine Finset.sum_congr rfl (fun l hl ↦ ?_)
    have hmM : m ≤ M - 1 := (Finset.mem_Icc.mp hm).2
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmT : (M + m) + 1 ≤ T := by omega
    rw [intervalIntegral.integral_const_mul,
      integral_pow_mul_log_partialFraction_term hmT hl1, mul_one_div]
    have hcast : ((M + m : ℕ) : ℝ) = (M : ℝ) + (m : ℝ) := Nat.cast_add M m
    rw [hcast, sub_add_eq_sub_sub]

/-- **Arbitrary-$M$ Moment Recovery**: if $2M \le T$ and the coefficients $A_{ml}, B_{ml}$
satisfy `chordalProductPartialFractionPolyLHS M A B (T + p) = 1`, then
$$\int_0^1 x^p \mathrm{chordalProductPartialFractionPDF}(M, T, A, B, x) \, dx
  = \mathcal{M}_p(T, M).$$ -/
theorem integral_pow_mul_chordalProductPartialFractionPDF_eq_momentFormula
    {M T : ℕ} (h2M : 2 * M ≤ T) (A B : ℕ → ℕ → ℝ) (p : ℕ)
    (hpoly : chordalProductPartialFractionPolyLHS M A B ((T : ℝ) + (p : ℝ)) = 1) :
    (∫ x in (0 : ℝ)..1, x ^ p * chordalProductPartialFractionPDF M T A B x) =
      chordalProductMomentFormula M T (p : ℝ) := by
  have hA : ∀ m ∈ Finset.Icc 1 M, (T : ℝ) + (p : ℝ) - (m : ℝ) ≠ 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
    have : (m : ℝ) < (T : ℝ) + (p : ℝ) := by
      have h1 : m < T + p := by omega
      exact_mod_cast h1
    linarith
  have hB : ∀ m ∈ Finset.Icc 1 (M - 1), (T : ℝ) + (p : ℝ) - (M : ℝ) - (m : ℝ) ≠ 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmM : m ≤ M - 1 := (Finset.mem_Icc.mp hm).2
    have : (M : ℝ) + (m : ℝ) < (T : ℝ) + (p : ℝ) := by
      have h1 : M + m < T + p := by omega
      exact_mod_cast h1
    linarith
  have hD_ne : chordalProductDenomPoly M ((T : ℝ) + (p : ℝ)) ≠ 0 := by
    unfold chordalProductDenomPoly
    exact mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr (fun m hm ↦ pow_ne_zero m (hA m hm)))
      (Finset.prod_ne_zero_iff.mpr (fun m hm ↦ pow_ne_zero (M - m) (hB m hm)))
  have hLHS := chordalProductPartialFractionPolyLHS_eq_mul_denomPoly M A B hA hB
  rw [hpoly] at hLHS
  have hp : 2 * (M : ℝ) - (T : ℝ) - 1 < (p : ℝ) := by
    have hT_real : 2 * (M : ℝ) ≤ (T : ℝ) := by exact_mod_cast h2M
    have hp_real : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    linarith
  rw [integral_pow_mul_chordalProductPartialFractionPDF_eq h2M A B p,
    chordalProductMomentFormula_eq_chordalProductDenomPoly_div h2M hp]
  apply mul_right_cancel₀ hD_ne
  rw [div_mul_cancel₀ _ hD_ne, mul_assoc,
    mul_comm _ (chordalProductDenomPoly M ((T : ℝ) + (p : ℝ))),
    ← hLHS, mul_one]

/-- **Arbitrary-$M$ Law & CDF Recovery from Any Solution of the Polynomial System**: for
$2M \le T$, any solution $(A, B)$ of `∀ x, chordalProductPartialFractionPolyLHS M A B x = 1`,
and any $V_0 \in \mathbb{G}r(M, \mathbb{C}^T)$, the partial-fraction PDF $f_M(\cdot; T)$ is
nonnegative on $[0, 1]$, the law of `chordalProduct V₀` under `grassmannianHaarProb` equals
`volume.withDensity` with density $\mathbf{1}_{(0, 1)} f_M(\cdot; T)$, and for every
$\delta \in [0, 1]$, $F_M(\delta; T) = \int_0^\delta f_M(x; T) \, dx$. -/
theorem map_chordalProduct_eq_withDensity_partialFractionPDF_of_poly {M T : ℕ} (h2M : 2 * M ≤ T)
    {A B : ℕ → ℕ → ℝ} (hpoly : ∀ x : ℝ, chordalProductPartialFractionPolyLHS M A B x = 1)
    (V₀ : finiteGrassmannian ℂ M T) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ chordalProductPartialFractionPDF M T A B x) ∧
      ((grassmannianHaarProb (le_of_two_mul_le h2M)).map (chordalProduct V₀) =
        volume.withDensity (fun x ↦
          ENNReal.ofReal (Set.indicator (Set.Ioo 0 1)
            (chordalProductPartialFractionPDF M T A B) x))) ∧
      (∀ δ ∈ Set.Icc (0 : ℝ) 1,
        chordalProductCDF M T δ =
          ∫ x in (0 : ℝ)..δ, chordalProductPartialFractionPDF M T A B x) := by
  have hmain := betaProductMeasure_eq_withDensity_and_cdf_eq_integral h2M
    (continuous_chordalProductPartialFractionPDF h2M A B)
    (fun n ↦ integral_pow_mul_chordalProductPartialFractionPDF_eq_momentFormula
      h2M A B n (hpoly ((T : ℝ) + (n : ℝ))))
  refine ⟨hmain.1, ?_, hmain.2.2⟩
  rw [map_chordalProduct_grassmannianHaarProb_eq_betaProductMeasure h2M V₀, ← hmain.2.1]

/-- Canonical general-$M$ partial-fraction probability density function $f_M(x; T)$ supported on
$(0, 1)$. -/
noncomputable def chordalProductPartialFractionPDFCanonical (M T : ℕ) (x : ℝ) : ℝ :=
  Set.indicator (Set.Ioo 0 1)
    (chordalProductPartialFractionPDF M T
      (chordalProductPartialFractionCoeffA M)
      (chordalProductPartialFractionCoeffB M)) x

/-- **Unconditional Arbitrary-$M$ Law**: for any $1 \le M$, $2M \le T$, and any fixed
$V_0 \in \mathbb{G}r(M, \mathbb{C}^T)$, the law of $\det(I_M - B^H A A^H B)$ under
$\mu_{\mathrm{Gr}}$ has Lebesgue probability density
`chordalProductPartialFractionPDFCanonical M T`. -/
theorem map_chordalProduct_eq_withDensity_chordalProductPartialFractionPDFCanonical
    {M T : ℕ} (hM : 1 ≤ M) (h2M : 2 * M ≤ T) (V₀ : finiteGrassmannian ℂ M T) :
    (grassmannianHaarProb (le_of_two_mul_le h2M)).map (chordalProduct V₀) =
      volume.withDensity (fun x ↦
        ENNReal.ofReal (chordalProductPartialFractionPDFCanonical M T x)) :=
  (map_chordalProduct_eq_withDensity_partialFractionPDF_of_poly h2M
    (chordalProductPartialFractionPolyLHS_coeffA_coeffB hM) V₀).2.1

/-- **Unconditional Arbitrary-$M$ CDF Integral**: for any $1 \le M$, $2M \le T$, any fixed
$V_0 \in \mathbb{G}r(M, \mathbb{C}^T)$, and any $\delta \in [0, 1]$,
$$\mathbb{P}(\det(I_M - B^H A A^H B) \le \delta) =
  \int_0^\delta f_M^{\mathrm{canon}}(x; T) \, dx.$$ -/
theorem measureReal_chordalProduct_le_eq_integral_partialFractionPDFCanonical
    {M T : ℕ} (hM : 1 ≤ M) (h2M : 2 * M ≤ T) (V₀ : finiteGrassmannian ℂ M T)
    {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    (grassmannianHaarProb (le_of_two_mul_le h2M)).real
        {W : finiteGrassmannian ℂ M T | chordalProduct V₀ W ≤ δ} =
      ∫ x in (0 : ℝ)..δ, chordalProductPartialFractionPDF M T
        (chordalProductPartialFractionCoeffA M)
        (chordalProductPartialFractionCoeffB M) x := by
  rw [measureReal_chordalProduct_le_eq_chordalProductCDF h2M V₀ δ]
  exact (map_chordalProduct_eq_withDensity_partialFractionPDF_of_poly h2M
    (chordalProductPartialFractionPolyLHS_coeffA_coeffB hM) V₀).2.2 δ hδ

end Papers.arxiv_2210_02125
