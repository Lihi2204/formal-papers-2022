module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Hamzehnejad, M. M. Hosseini, A. Salemi,
   "An improved bound on Legendre approximation", arXiv:2207.13477,
   https://arxiv.org/abs/2207.13477. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_13477.AuxiliaryBounds

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Legendre Coefficient Bounds (Theorems 1 and 3)

Formalizes Theorems 1 and 3 of Hamzehnejad, Hosseini, and Salemi (`arXiv:2207.13477`):
- **Theorem 1**: For $n \ge r + 2$, if $f, f', \dots, f^{(r-1)}$ are
  absolutely continuous on $[-1, 1]$ and $f^{(r)}$ has bounded variation with total variation $U_r$,
  $$|a_n| \le \gamma_{n, r} U_r =
    \frac{\mathbf{A}(n + 1/2) U_r}{\prod_{j=1}^{r+1}(n - r + 2j - 3/2)\sqrt{n - r + 1/3}},$$
  with strict inequality when $U_r > 0$. We also record an explicit boundary witness showing that
  Theorem 1 fails at $n = r$ (for $f = L_r$).
- **Theorem 3**: For $n \ge r + 1$, using Durand's Gegenbauer estimate
  (`abs_legendreCurl_le_gamma`) and Lemma 5 (`gammaTreeSum_eq`),
  $$|a_n| \le \frac{U_r (n + 1/2) \Gamma((n - r)/2)}
    {2^r \sqrt{\pi} (n + r + 1) \Gamma((n + r + 1)/2)},$$
  matching Xiang–Liu (2020), with a boundary witness at $n = r$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped Polynomial

namespace Papers.arxiv_2207_13477

private lemma antonovConst_pos : 0 < Polynomial.antonovConst := by
  rw [Polynomial.antonovConst_def]
  norm_num

private lemma antonovConst_nonneg : 0 ≤ Polynomial.antonovConst :=
  antonovConst_pos.le

private lemma iteratedDeriv_polynomial_eval (p : ℝ[X]) (k : ℕ) :
    iteratedDeriv k (fun x : ℝ ↦ p.eval x) =
      fun x : ℝ ↦ ((Polynomial.derivative^[k]) p).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    ext x
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact ((Polynomial.derivative^[k]) p).hasDerivAt x |>.deriv

private lemma sum_poly_coeff {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private lemma legendreCoeffIcc_legendre_self (r : ℕ) :
    Approximation.legendreCoeffIcc (fun x : ℝ ↦ (Polynomial.legendre r).eval x) r = 1 := by
  have hproj := Approximation.legendreProjIcc_poly
    (p := r) (q := Polynomial.legendre r) (Polynomial.natDegree_legendre r).le
  have hcoeff := congr_arg (fun p : ℝ[X] ↦ p.coeff r) hproj
  rw [Approximation.legendreProjIcc_def, sum_poly_coeff, Finset.sum_eq_single r] at hcoeff
  · simp only [Polynomial.coeff_C_mul] at hcoeff
    have hlc0 : (Polynomial.legendre r).coeff (Polynomial.legendre r).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.legendre_ne_zero r)
    rw [Polynomial.natDegree_legendre r] at hlc0
    exact mul_right_cancel₀ hlc0 (by simpa using hcoeff)
  · intro m hm hmr
    have hm_lt : m < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hmr
    simp only [Polynomial.coeff_C_mul]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((Polynomial.natDegree_legendre m).trans_lt hm_lt), mul_zero]
  · intro hr_not
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hr_not

private lemma eval_list_sum_poly (l : List ℝ[X]) (x : ℝ) :
    l.sum.eval x = (l.map fun p ↦ p.eval x).sum := by
  induction l with
  | nil => simp
  | cons p tl ih => simp [ih]

private lemma list_abs_sum_le_sum_abs (l : List ℝ) :
    |l.sum| ≤ (l.map abs).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (abs_add_le a tl.sum).trans (add_le_add_right ih |a|)

/-! ### Section 1: Theorem 1 -/

section TheoremOne

/-- The improved Legendre coefficient decay factor $\gamma_{n,r}$ in Theorem 1
and Remark 1:
$$\gamma_{n,r} = \frac{\mathbf{A}(n + 1/2)}
  {\prod_{j=1}^{r+1}(n - r + 2j - 3/2)\sqrt{n - r + 1/3}}.$$ -/
def legendreCoeffAntonovFactor (n r : ℕ) : ℝ :=
  Polynomial.antonovConst * ((n : ℝ) + 1 / 2) /
    ((∏ j ∈ Finset.range (r + 1), ((n : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2)) *
      Real.sqrt ((n : ℝ) - (r : ℝ) + 1 / 3))

/-- Definitional unfolding of `Papers.arxiv_2207_13477.legendreCoeffAntonovFactor`. -/
lemma legendreCoeffAntonovFactor_def (n r : ℕ) :
    legendreCoeffAntonovFactor n r =
      Polynomial.antonovConst * ((n : ℝ) + 1 / 2) /
        ((∏ j ∈ Finset.range (r + 1), ((n : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2)) *
          Real.sqrt ((n : ℝ) - (r : ℝ) + 1 / 3)) := rfl

/-- Positivity of $\gamma_{n, r}$ for $r + 1 \le n$. -/
theorem legendreCoeffAntonovFactor_pos {n r : ℕ} (hrn : r + 1 ≤ n) :
    0 < legendreCoeffAntonovFactor n r := by
  have hrn_r : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hrn
  rw [legendreCoeffAntonovFactor_def]
  refine div_pos (mul_pos antonovConst_pos (by linarith)) ?_
  refine mul_pos (Finset.prod_pos fun j _ ↦ ?_) (Real.sqrt_pos.mpr (by linarith))
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  push_cast
  linarith

/-- Connection between $\gamma_{n, r}$ and the closed-form leaf sum $S_n^r$ (`treeSum_eq`):
$$\gamma_{n, r} = \frac{\mathbf{A}(n + 1/2) S_n^r}{\sqrt{n - r + 1/3}}.$$ -/
theorem legendreCoeffAntonovFactor_eq_treeSum {n r : ℕ} (hrn : r + 1 ≤ n) :
    legendreCoeffAntonovFactor n r =
      Polynomial.antonovConst * ((n : ℝ) + 1 / 2) * treeSum n r /
        Real.sqrt ((n : ℝ) - (r : ℝ) + 1 / 3) := by
  have hrn_r : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hrn
  rw [legendreCoeffAntonovFactor_def, treeSum_eq (by omega)]
  have hprod :
      ∏ j ∈ Finset.range (r + 1), (2 * (n : ℝ) - 2 * (r : ℝ) + 4 * (j : ℝ) + 1) =
        (2 : ℝ) ^ (r + 1) *
          ∏ j ∈ Finset.range (r + 1), ((n : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2) := by
    have h2 : (2 : ℝ) ^ (r + 1) = ∏ _j ∈ Finset.range (r + 1), (2 : ℝ) := by
      simp [Finset.prod_const]
    rw [h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  rw [hprod]
  have h2_ne : (2 : ℝ) ^ (r + 1) ≠ 0 := by positivity
  have hP_ne :
      (∏ j ∈ Finset.range (r + 1), ((n : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    push_cast
    linarith
  have hsq_ne : Real.sqrt ((n : ℝ) - (r : ℝ) + 1 / 3) ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith)).ne'
  field_simp [h2_ne, hP_ne, hsq_ne]

private lemma curlTreeList_nonempty (n r : ℕ) : curlTreeList n r ≠ [] := by
  intro h
  have hlen := curlTreeList_length n r
  rw [h, List.length_nil] at hlen
  exact absurd hlen.symm (by positivity)

private lemma list_continuous_sum {α : Type*} (l : List α) (f : α → ℝ → ℝ)
    (hf : ∀ a ∈ l, Continuous (f a)) :
    Continuous (fun x ↦ (l.map fun a ↦ f a x).sum) := by
  induction l with
  | nil => simp [continuous_const]
  | cons a tl ihl =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a (List.mem_cons_self ..)).add
      (ihl fun b hb ↦ hf b (List.mem_cons_of_mem _ hb))

private lemma list_sum_lt_sum_of_nonempty {α : Type*} {l : List α} (hl : l ≠ [])
    {f g : α → ℝ} (hfg : ∀ a ∈ l, f a < g a) :
    (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    cases tl with
    | nil =>
      simp only [List.map_nil, List.sum_nil, add_zero]
      exact hfg a (List.mem_cons_self ..)
    | cons b tl' =>
      exact add_lt_add (hfg a (List.mem_cons_self ..))
        (ih (List.cons_ne_nil _ _) fun c hc ↦ hfg c (List.mem_cons_of_mem _ hc))

private lemma abs_curlTreePoly_lt_treeSum {n r : ℕ} (hrn : r + 2 ≤ n) :
    ∃ M : ℝ, 0 ≤ M ∧ M < Polynomial.antonovConst * treeSum n r /
        Real.sqrt ((n : ℝ) - (r : ℝ) + 1 / 3) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(curlTreePoly n r).eval x| ≤ M := by
  have hrn_r : (r : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hrn
  let majorant : ℝ → ℝ := fun x ↦
    ((curlTreeList n r).map fun leaf ↦
      |(legendreCurl (((n : ℤ) + leaf.shift).toNat)).eval x| / leaf.denom).sum
  have hmaj_cont : Continuous majorant :=
    list_continuous_sum (curlTreeList n r) _ fun leaf _ ↦
      ((legendreCurl _).continuous.abs).div_const _
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hmaj_cont.continuousOn
  refine ⟨majorant x₀, ?_, ?_, ?_⟩
  · dsimp only [majorant]
    refine List.sum_nonneg fun y hy ↦ ?_
    rcases List.mem_map.mp hy with ⟨leaf, hleaf, rfl⟩
    exact div_nonneg (abs_nonneg _) (curlTreeList_denom_pos (by omega) hleaf).le
  · have hleaf_strict : ∀ leaf ∈ curlTreeList n r,
        |(legendreCurl (((n : ℤ) + leaf.shift).toNat)).eval x₀| / leaf.denom <
          Polynomial.antonovConst * (2 / (leaf.denom * (2 * ((n : ℝ) + (leaf.shift : ℝ)) + 1))) /
            Real.sqrt ((n : ℝ) - (r : ℝ) + 1 / 3) := by
      intro leaf hleaf
      have hdenom_pos : 0 < leaf.denom := curlTreeList_denom_pos (by omega) hleaf
      have hshift := curlTreeList_shift_bounds n r hleaf
      have hm_ge2 : 2 ≤ ((n : ℤ) + leaf.shift).toNat := by omega
      have hm_cast : ((((n : ℤ) + leaf.shift).toNat : ℕ) : ℝ) =
          (n : ℝ) + (leaf.shift : ℝ) := by
        have hnonneg : (0 : ℤ) ≤ (n : ℤ) + leaf.shift := by omega
        have habs : ((((n : ℤ) + leaf.shift).toNat : ℕ) : ℤ) = (n : ℤ) + leaf.shift :=
          Int.toNat_of_nonneg hnonneg
        exact_mod_cast habs
      have hsr : -(r : ℝ) ≤ (leaf.shift : ℝ) := by exact_mod_cast hshift.1
      have hsq_le : Real.sqrt ((n : ℝ) - (r : ℝ) + 1 / 3) ≤
          Real.sqrt ((n : ℝ) + (leaf.shift : ℝ) + 1 / 3) :=
        Real.sqrt_le_sqrt (by linarith)
      have hsq_pos1 : 0 < Real.sqrt ((n : ℝ) - (r : ℝ) + 1 / 3) :=
        Real.sqrt_pos.mpr (by linarith)
      have hsq_pos2 : 0 < Real.sqrt ((n : ℝ) + (leaf.shift : ℝ) + 1 / 3) :=
        Real.sqrt_pos.mpr (by linarith)
      have h2m_pos : 0 < 2 * ((n : ℝ) + (leaf.shift : ℝ)) + 1 := by linarith
      have hcurl_lt :
          |(legendreCurl (((n : ℤ) + leaf.shift).toNat)).eval x₀| <
            2 * Polynomial.antonovConst /
              ((2 * ((n : ℝ) + (leaf.shift : ℝ)) + 1) *
                Real.sqrt ((n : ℝ) + (leaf.shift : ℝ) + 1 / 3)) := by
        by_cases hx1 : x₀ = 1
        · subst hx1
          rw [legendreCurl_eval_one, abs_zero]
          exact div_pos (mul_pos (by norm_num) antonovConst_pos) (mul_pos h2m_pos hsq_pos2)
        · by_cases hx_neg1 : x₀ = -1
          · subst hx_neg1
            rw [legendreCurl_eval_neg_one, abs_zero]
            exact div_pos (mul_pos (by norm_num) antonovConst_pos) (mul_pos h2m_pos hsq_pos2)
          · have hx_ioo : x₀ ∈ Set.Ioo (-1 : ℝ) 1 :=
              ⟨lt_of_le_of_ne hx₀_mem.1 (Ne.symm hx_neg1), lt_of_le_of_ne hx₀_mem.2 hx1⟩
            have hlt := abs_legendreCurl_lt hm_ge2 hx_ioo
            rw [hm_cast] at hlt
            have hrpow_le : (1 - x₀ ^ 2) ^ ((1 : ℝ) / 4) ≤ 1 :=
              Real.rpow_le_one (by nlinarith [hx_ioo.1, hx_ioo.2])
                (by nlinarith [sq_nonneg x₀]) (by norm_num)
            have hstep :
                Polynomial.antonovConst * (1 - x₀ ^ 2) ^ ((1 : ℝ) / 4) /
                    (((n : ℝ) + (leaf.shift : ℝ) + 1 / 2) *
                      Real.sqrt ((n : ℝ) + (leaf.shift : ℝ) + 1 / 3)) ≤
                  2 * Polynomial.antonovConst /
                    ((2 * ((n : ℝ) + (leaf.shift : ℝ)) + 1) *
                      Real.sqrt ((n : ℝ) + (leaf.shift : ℝ) + 1 / 3)) := by
              have hm12_pos : 0 < (n : ℝ) + (leaf.shift : ℝ) + 1 / 2 := by linarith
              have hd1 : 0 < ((n : ℝ) + (leaf.shift : ℝ) + 1 / 2) *
                  Real.sqrt ((n : ℝ) + (leaf.shift : ℝ) + 1 / 3) := mul_pos hm12_pos hsq_pos2
              have hd2 : 0 < (2 * ((n : ℝ) + (leaf.shift : ℝ)) + 1) *
                  Real.sqrt ((n : ℝ) + (leaf.shift : ℝ) + 1 / 3) := mul_pos h2m_pos hsq_pos2
              rw [div_le_div_iff₀ hd1 hd2]
              have hA := antonovConst_nonneg
              have hlin_id :
                  2 * (((n : ℝ) + (leaf.shift : ℝ) + 1 / 2) *
                      Real.sqrt ((n : ℝ) + (leaf.shift : ℝ) + 1 / 3)) =
                    (2 * ((n : ℝ) + (leaf.shift : ℝ)) + 1) *
                      Real.sqrt ((n : ℝ) + (leaf.shift : ℝ) + 1 / 3) := by ring
              calc
                Polynomial.antonovConst * (1 - x₀ ^ 2) ^ ((1 : ℝ) / 4) *
                    ((2 * ((n : ℝ) + (leaf.shift : ℝ)) + 1) *
                      Real.sqrt ((n : ℝ) + (leaf.shift : ℝ) + 1 / 3))
                    ≤ (Polynomial.antonovConst * 1) *
                        ((2 * ((n : ℝ) + (leaf.shift : ℝ)) + 1) *
                          Real.sqrt ((n : ℝ) + (leaf.shift : ℝ) + 1 / 3)) :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hrpow_le hA) hd2.le
                _ = 2 * Polynomial.antonovConst *
                      (((n : ℝ) + (leaf.shift : ℝ) + 1 / 2) *
                        Real.sqrt ((n : ℝ) + (leaf.shift : ℝ) + 1 / 3)) := by
                      rw [← hlin_id]; ring
            exact hlt.trans_le hstep
      calc
        |(legendreCurl (((n : ℤ) + leaf.shift).toNat)).eval x₀| / leaf.denom
            < (2 * Polynomial.antonovConst /
                ((2 * ((n : ℝ) + (leaf.shift : ℝ)) + 1) *
                  Real.sqrt ((n : ℝ) + (leaf.shift : ℝ) + 1 / 3))) / leaf.denom :=
              div_lt_div_of_pos_right hcurl_lt hdenom_pos
        _ ≤ (2 * Polynomial.antonovConst /
                ((2 * ((n : ℝ) + (leaf.shift : ℝ)) + 1) *
                  Real.sqrt ((n : ℝ) - (r : ℝ) + 1 / 3))) / leaf.denom := by
              refine div_le_div_of_nonneg_right ?_ hdenom_pos.le
              refine div_le_div_of_nonneg_left
                (mul_nonneg (by norm_num) antonovConst_nonneg)
                (mul_pos h2m_pos hsq_pos1) ?_
              exact mul_le_mul_of_nonneg_left hsq_le h2m_pos.le
        _ = Polynomial.antonovConst *
              (2 / (leaf.denom * (2 * ((n : ℝ) + (leaf.shift : ℝ)) + 1))) /
              Real.sqrt ((n : ℝ) - (r : ℝ) + 1 / 3) := by
              field_simp [hdenom_pos.ne', h2m_pos.ne', hsq_pos1.ne']
    have hsum_lt :
        majorant x₀ <
          ((curlTreeList n r).map fun leaf ↦
            Polynomial.antonovConst * (2 / (leaf.denom * (2 * ((n : ℝ) + (leaf.shift : ℝ)) + 1))) /
              Real.sqrt ((n : ℝ) - (r : ℝ) + 1 / 3)).sum := by
      dsimp only [majorant]
      exact list_sum_lt_sum_of_nonempty (curlTreeList_nonempty n r) hleaf_strict
    have hsum_eq :
        ((curlTreeList n r).map fun leaf ↦
          Polynomial.antonovConst * (2 / (leaf.denom * (2 * ((n : ℝ) + (leaf.shift : ℝ)) + 1))) /
            Real.sqrt ((n : ℝ) - (r : ℝ) + 1 / 3)).sum =
          Polynomial.antonovConst * treeSum n r / Real.sqrt ((n : ℝ) - (r : ℝ) + 1 / 3) := by
      rw [treeSum_def]
      generalize curlTreeList n r = l
      induction l with
      | nil => simp
      | cons leaf tl ihl =>
        simp only [List.map_cons, List.sum_cons, ihl]
        ring
    rwa [hsum_eq] at hsum_lt
  · intro x hx
    refine le_trans ?_ (hx₀_max hx)
    rw [curlTreePoly_def]
    dsimp only [majorant]
    rw [eval_list_sum_poly, List.map_map]
    refine (list_abs_sum_le_sum_abs _).trans ?_
    rw [List.map_map]
    refine List.sum_le_sum fun leaf hleaf ↦ ?_
    simp only [Function.comp_apply, Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_div]
    rw [abs_of_pos (curlTreeList_denom_pos (by omega) hleaf),
      curlTreeList_abs_sign n r hleaf, one_div, inv_mul_eq_div]

/-- **Theorem 1, non-strict form on BV functions**:
for $n \ge r + 2$, if $f, f', \dots, f^{(r - 1)}$ are absolutely continuous on $[-1, 1]$ and
$f^{(r)}$ has bounded variation on $[-1, 1]$, then
$$|a_n| \le \gamma_{n, r}\, V_{[-1, 1]}(f^{(r)}).$$ -/
theorem abs_legendreCoeffIcc_le_antonov_variationBound {f : ℝ → ℝ} {r n : ℕ} (hrn : r + 2 ≤ n)
    (hac : ∀ k < r, AbsolutelyContinuousOnInterval (iteratedDeriv k f) (-1) 1)
    (hbv : BoundedVariationOn (iteratedDeriv r f) (Set.Icc (-1 : ℝ) 1)) :
    |Approximation.legendreCoeffIcc f n| ≤
      legendreCoeffAntonovFactor n r * variationBound (iteratedDeriv r f) := by
  obtain ⟨M, hM_nn, hM_lt, hM_bound⟩ := abs_curlTreePoly_lt_treeSum hrn
  rw [legendreCoeffIcc_eq_integral_iteratedDeriv (by omega) hac, abs_mul, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1 / 2)]
  have hibp := abs_integral_mul_deriv_le_variationBound hbv
    (fun x _ ↦ (curlTreePoly n r).hasDerivAt x)
    (Polynomial.derivative (curlTreePoly n r)).continuous.continuousOn
    (curlTreePoly_eval_neg_one n r) (curlTreePoly_eval_one n r) hM_nn hM_bound
  have hfac :
      ((n : ℝ) + 1 / 2) * M ≤ legendreCoeffAntonovFactor n r := by
    rw [legendreCoeffAntonovFactor_eq_treeSum (by omega)]
    calc
      ((n : ℝ) + 1 / 2) * M
          ≤ ((n : ℝ) + 1 / 2) *
              (Polynomial.antonovConst * treeSum n r / Real.sqrt ((n : ℝ) - (r : ℝ) + 1 / 3)) :=
            mul_le_mul_of_nonneg_left hM_lt.le (by positivity)
      _ = Polynomial.antonovConst * ((n : ℝ) + 1 / 2) * treeSum n r /
              Real.sqrt ((n : ℝ) - (r : ℝ) + 1 / 3) := by ring
  calc
    ((n : ℝ) + 1 / 2) *
        |∫ x in (-1 : ℝ)..1,
          iteratedDeriv r f x * (Polynomial.derivative (curlTreePoly n r)).eval x|
        ≤ ((n : ℝ) + 1 / 2) * (M * variationBound (iteratedDeriv r f)) :=
          mul_le_mul_of_nonneg_left hibp (by positivity)
    _ = (((n : ℝ) + 1 / 2) * M) * variationBound (iteratedDeriv r f) := by ring
    _ ≤ legendreCoeffAntonovFactor n r * variationBound (iteratedDeriv r f) :=
          mul_le_mul_of_nonneg_right hfac (variationBound_nonneg _)

/-- **Theorem 1, strict form on BV functions**:
when $n \ge r + 2$ and $0 < V_{[-1, 1]}(f^{(r)})$, strict inequality holds:
$$|a_n| < \gamma_{n, r}\, V_{[-1, 1]}(f^{(r)}).$$ -/
theorem abs_legendreCoeffIcc_lt_antonov_variationBound {f : ℝ → ℝ} {r n : ℕ} (hrn : r + 2 ≤ n)
    (hac : ∀ k < r, AbsolutelyContinuousOnInterval (iteratedDeriv k f) (-1) 1)
    (hbv : BoundedVariationOn (iteratedDeriv r f) (Set.Icc (-1 : ℝ) 1))
    (hU : 0 < variationBound (iteratedDeriv r f)) :
    |Approximation.legendreCoeffIcc f n| <
      legendreCoeffAntonovFactor n r * variationBound (iteratedDeriv r f) := by
  obtain ⟨M, hM_nn, hM_lt, hM_bound⟩ := abs_curlTreePoly_lt_treeSum hrn
  rw [legendreCoeffIcc_eq_integral_iteratedDeriv (by omega) hac, abs_mul, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1 / 2)]
  have hibp := abs_integral_mul_deriv_le_variationBound hbv
    (fun x _ ↦ (curlTreePoly n r).hasDerivAt x)
    (Polynomial.derivative (curlTreePoly n r)).continuous.continuousOn
    (curlTreePoly_eval_neg_one n r) (curlTreePoly_eval_one n r) hM_nn hM_bound
  have hfac :
      ((n : ℝ) + 1 / 2) * M < legendreCoeffAntonovFactor n r := by
    rw [legendreCoeffAntonovFactor_eq_treeSum (by omega)]
    calc
      ((n : ℝ) + 1 / 2) * M
          < ((n : ℝ) + 1 / 2) *
              (Polynomial.antonovConst * treeSum n r / Real.sqrt ((n : ℝ) - (r : ℝ) + 1 / 3)) :=
            mul_lt_mul_of_pos_left hM_lt (by positivity)
      _ = Polynomial.antonovConst * ((n : ℝ) + 1 / 2) * treeSum n r /
              Real.sqrt ((n : ℝ) - (r : ℝ) + 1 / 3) := by ring
  calc
    ((n : ℝ) + 1 / 2) *
        |∫ x in (-1 : ℝ)..1,
          iteratedDeriv r f x * (Polynomial.derivative (curlTreePoly n r)).eval x|
        ≤ ((n : ℝ) + 1 / 2) * (M * variationBound (iteratedDeriv r f)) :=
          mul_le_mul_of_nonneg_left hibp (by positivity)
    _ = (((n : ℝ) + 1 / 2) * M) * variationBound (iteratedDeriv r f) := by ring
    _ < legendreCoeffAntonovFactor n r * variationBound (iteratedDeriv r f) :=
          mul_lt_mul_of_pos_right hfac hU

/-- **Theorem 1, non-strict form for $f^{(r)}$ absolutely
continuous**: for $n \ge r + 2$ and $f, \dots, f^{(r)}$ absolutely continuous on $[-1, 1]$,
$$|a_n| \le \gamma_{n, r} \int_{-1}^{1} |f^{(r + 1)}(x)|\,dx.$$ -/
theorem abs_legendreCoeffIcc_le_antonov_integral_deriv {f : ℝ → ℝ} {r n : ℕ} (hrn : r + 2 ≤ n)
    (hac : ∀ k ≤ r, AbsolutelyContinuousOnInterval (iteratedDeriv k f) (-1) 1) :
    |Approximation.legendreCoeffIcc f n| ≤
      legendreCoeffAntonovFactor n r * ∫ x in (-1 : ℝ)..1, |iteratedDeriv (r + 1) f x| := by
  have hbv : BoundedVariationOn (iteratedDeriv r f) (Set.Icc (-1 : ℝ) 1) :=
    (hac r le_rfl).boundedVariationOn.mono (by rw [Set.uIcc_of_le (by norm_num)])
  refine (abs_legendreCoeffIcc_le_antonov_variationBound hrn
    (fun k hk ↦ hac k hk.le) hbv).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (legendreCoeffAntonovFactor_pos (by omega)).le
  simpa only [iteratedDeriv_succ] using variationBound_le_integral_abs_deriv (hac r le_rfl)

/-- **Theorem 1, strict form for $f^{(r)}$ absolutely continuous**:
for $n \ge r + 2$ and $0 < \int_{-1}^1 |f^{(r + 1)}(x)|\,dx$,
$$|a_n| < \gamma_{n, r} \int_{-1}^{1} |f^{(r + 1)}(x)|\,dx.$$ -/
theorem abs_legendreCoeffIcc_lt_antonov_integral_deriv {f : ℝ → ℝ} {r n : ℕ} (hrn : r + 2 ≤ n)
    (hac : ∀ k ≤ r, AbsolutelyContinuousOnInterval (iteratedDeriv k f) (-1) 1)
    (hU : 0 < ∫ x in (-1 : ℝ)..1, |iteratedDeriv (r + 1) f x|) :
    |Approximation.legendreCoeffIcc f n| <
      legendreCoeffAntonovFactor n r * ∫ x in (-1 : ℝ)..1, |iteratedDeriv (r + 1) f x| := by
  have hbv : BoundedVariationOn (iteratedDeriv r f) (Set.Icc (-1 : ℝ) 1) :=
    (hac r le_rfl).boundedVariationOn.mono (by rw [Set.uIcc_of_le (by norm_num)])
  by_cases hV0 : variationBound (iteratedDeriv r f) = 0
  · have hle := abs_legendreCoeffIcc_le_antonov_variationBound hrn (fun k hk ↦ hac k hk.le) hbv
    rw [hV0, mul_zero] at hle
    exact hle.trans_lt (mul_pos (legendreCoeffAntonovFactor_pos (by omega)) hU)
  · have hVpos : 0 < variationBound (iteratedDeriv r f) :=
      lt_of_le_of_ne (variationBound_nonneg _) (Ne.symm hV0)
    refine (abs_legendreCoeffIcc_lt_antonov_variationBound hrn
      (fun k hk ↦ hac k hk.le) hbv hVpos).trans_le ?_
    refine mul_le_mul_of_nonneg_left ?_ (legendreCoeffAntonovFactor_pos (by omega)).le
    simpa only [iteratedDeriv_succ] using variationBound_le_integral_abs_deriv (hac r le_rfl)

/-- Boundary witness for Theorem 1: at $n = r$, the bound fails for $f = L_r$,
since $a_r(L_r) = 1$ while $L_r^{(r + 1)} = 0$ (and $U_r = 0$). -/
theorem not_abs_legendreCoeffIcc_le_at_eq (r : ℕ) :
    ¬(|Approximation.legendreCoeffIcc (fun x : ℝ ↦ (Polynomial.legendre r).eval x) r| ≤
        legendreCoeffAntonovFactor r r *
          ∫ x in (-1 : ℝ)..1,
            |iteratedDeriv (r + 1) (fun x : ℝ ↦ (Polynomial.legendre r).eval x) x|) := by
  have hcoeff := legendreCoeffIcc_legendre_self r
  have hderiv :
      iteratedDeriv (r + 1) (fun x : ℝ ↦ (Polynomial.legendre r).eval x) = 0 := by
    have hnat : (Polynomial.legendre r).natDegree < r + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_legendre r).le
    have hpoly : (Polynomial.derivative^[r + 1]) (Polynomial.legendre r) = 0 :=
      Polynomial.iterate_derivative_eq_zero hnat
    ext x
    rw [iteratedDeriv_polynomial_eval, hpoly]
    simp
  rw [hcoeff, abs_one, hderiv]
  simp only [Pi.zero_apply, abs_zero, intervalIntegral.integral_zero, mul_zero]
  norm_num

end TheoremOne

/-! ### Section 2: Theorem 3 -/

section TheoremThree

/-- The optimal Legendre coefficient decay factor in Theorem 3 and
Xiang–Liu (2020):
$$\frac{(n + 1/2)\,\Gamma((n - r)/2)}{2^r \sqrt{\pi}\,(n + r + 1)\,\Gamma((n + r + 1)/2)}.$$ -/
def legendreCoeffDurandFactor (n r : ℕ) : ℝ :=
  ((n : ℝ) + 1 / 2) * Real.Gamma (((n : ℝ) - (r : ℝ)) / 2) /
    ((2 : ℝ) ^ r * Real.sqrt Real.pi * ((n : ℝ) + (r : ℝ) + 1) *
      Real.Gamma (((n : ℝ) + (r : ℝ) + 1) / 2))

/-- Positivity of the Durand–Xiang–Liu decay factor for $r + 1 \le n$. -/
theorem legendreCoeffDurandFactor_pos {n r : ℕ} (hrn : r + 1 ≤ n) :
    0 < legendreCoeffDurandFactor n r := by
  have hrn_r : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hrn
  dsimp only [legendreCoeffDurandFactor]
  refine div_pos
    (mul_pos (by linarith) (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (mul_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr Real.pi_pos)) (by linarith))
      (Real.Gamma_pos_of_pos (by linarith)))

/-- **Theorem 3 on BV functions**:
for $n \ge r + 1$, if $f, f', \dots, f^{(r - 1)}$ are absolutely continuous on $[-1, 1]$ and
$f^{(r)}$ has bounded variation on $[-1, 1]$, then
$$|a_n| \le \frac{(n + 1/2)\,\Gamma((n - r)/2)}{2^r \sqrt{\pi}\,(n + r + 1)\,\Gamma((n + r + 1)/2)}
  \, V_{[-1, 1]}(f^{(r)}).$$ -/
theorem abs_legendreCoeffIcc_le_durand_variationBound {f : ℝ → ℝ} {r n : ℕ} (hrn : r + 1 ≤ n)
    (hac : ∀ k < r, AbsolutelyContinuousOnInterval (iteratedDeriv k f) (-1) 1)
    (hbv : BoundedVariationOn (iteratedDeriv r f) (Set.Icc (-1 : ℝ) 1)) :
    |Approximation.legendreCoeffIcc f n| ≤
      legendreCoeffDurandFactor n r * variationBound (iteratedDeriv r f) := by
  have hrn_r : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hrn
  rw [legendreCoeffIcc_eq_integral_iteratedDeriv hrn hac, abs_mul, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1 / 2)]
  have hM_bound : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(curlTreePoly n r).eval x| ≤ gammaTreeSum n r := by
    intro x hx
    rw [curlTreePoly_def, gammaTreeSum_def, eval_list_sum_poly, List.map_map]
    refine (list_abs_sum_le_sum_abs _).trans ?_
    rw [List.map_map]
    refine List.sum_le_sum fun leaf hleaf ↦ ?_
    simp only [Function.comp_apply, Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_div]
    have hdenom_pos := curlTreeList_denom_pos (by omega) hleaf
    have hshift := curlTreeList_shift_bounds n r hleaf
    have hm_ge1 : 1 ≤ ((n : ℤ) + leaf.shift).toNat := by omega
    have hm_cast : ((((n : ℤ) + leaf.shift).toNat : ℕ) : ℝ) =
        (n : ℝ) + (leaf.shift : ℝ) := by
      have hnonneg : (0 : ℤ) ≤ (n : ℤ) + leaf.shift := by omega
      have habs : ((((n : ℤ) + leaf.shift).toNat : ℕ) : ℤ) = (n : ℤ) + leaf.shift :=
        Int.toNat_of_nonneg hnonneg
      exact_mod_cast habs
    rw [abs_of_pos hdenom_pos, curlTreeList_abs_sign n r hleaf, one_div, inv_mul_eq_div]
    have hdur := abs_legendreCurl_le_gamma hm_ge1 hx
    rw [hm_cast] at hdur
    calc
      |(legendreCurl (((n : ℤ) + leaf.shift).toNat)).eval x| / leaf.denom
          ≤ (Real.Gamma (((n : ℝ) + (leaf.shift : ℝ)) / 2) /
              (Real.sqrt Real.pi * (((n : ℝ) + (leaf.shift : ℝ)) + 1) *
                Real.Gamma ((((n : ℝ) + (leaf.shift : ℝ)) + 1) / 2))) / leaf.denom :=
            div_le_div_of_nonneg_right hdur hdenom_pos.le
      _ = Real.Gamma (((n : ℝ) + (leaf.shift : ℝ)) / 2) /
            (Real.sqrt Real.pi * leaf.denom * (((n : ℝ) + (leaf.shift : ℝ)) + 1) *
              Real.Gamma ((((n : ℝ) + (leaf.shift : ℝ)) + 1) / 2)) := by
            rw [div_div]
            congr 1
            ring
  have hgamma_nn : 0 ≤ gammaTreeSum n r := by
    rw [gammaTreeSum_eq hrn]
    exact div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_pos.mpr Real.pi_pos).le)
        (by linarith)) (Real.Gamma_pos_of_pos (by linarith)).le)
  have hibp := abs_integral_mul_deriv_le_variationBound hbv
    (fun x _ ↦ (curlTreePoly n r).hasDerivAt x)
    (Polynomial.derivative (curlTreePoly n r)).continuous.continuousOn
    (curlTreePoly_eval_neg_one n r) (curlTreePoly_eval_one n r) hgamma_nn hM_bound
  calc
    ((n : ℝ) + 1 / 2) *
        |∫ x in (-1 : ℝ)..1,
          iteratedDeriv r f x * (Polynomial.derivative (curlTreePoly n r)).eval x|
        ≤ ((n : ℝ) + 1 / 2) * (gammaTreeSum n r * variationBound (iteratedDeriv r f)) :=
          mul_le_mul_of_nonneg_left hibp (by positivity)
    _ = legendreCoeffDurandFactor n r * variationBound (iteratedDeriv r f) := by
          rw [gammaTreeSum_eq hrn, legendreCoeffDurandFactor]
          ring

/-- **Theorem 3 for $f^{(r)}$ absolutely continuous**:
for $n \ge r + 1$ and $f, \dots, f^{(r)}$ absolutely continuous on $[-1, 1]$,
$$|a_n| \le \frac{(n + 1/2)\,\Gamma((n - r)/2)}{2^r \sqrt{\pi}\,(n + r + 1)\,\Gamma((n + r + 1)/2)}
  \int_{-1}^{1} |f^{(r + 1)}(x)|\,dx.$$ -/
theorem abs_legendreCoeffIcc_le_durand_integral_deriv {f : ℝ → ℝ} {r n : ℕ} (hrn : r + 1 ≤ n)
    (hac : ∀ k ≤ r, AbsolutelyContinuousOnInterval (iteratedDeriv k f) (-1) 1) :
    |Approximation.legendreCoeffIcc f n| ≤
      legendreCoeffDurandFactor n r * ∫ x in (-1 : ℝ)..1, |iteratedDeriv (r + 1) f x| := by
  have hbv : BoundedVariationOn (iteratedDeriv r f) (Set.Icc (-1 : ℝ) 1) :=
    (hac r le_rfl).boundedVariationOn.mono (by rw [Set.uIcc_of_le (by norm_num)])
  refine (abs_legendreCoeffIcc_le_durand_variationBound hrn
    (fun k hk ↦ hac k hk.le) hbv).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (legendreCoeffDurandFactor_pos hrn).le
  simpa only [iteratedDeriv_succ] using variationBound_le_integral_abs_deriv (hac r le_rfl)

/-- Boundary witness for Theorem 3: at $n = r$, $\Gamma((r - r)/2) = \Gamma(0)$ is
singular (and $a_r(L_r) = 1 > 0$ while $U_r(L_r) = 0$). -/
theorem not_abs_legendreCoeffIcc_le_durand_at_eq (r : ℕ) :
    ¬(|Approximation.legendreCoeffIcc (fun x : ℝ ↦ (Polynomial.legendre r).eval x) r| ≤
        legendreCoeffDurandFactor r r *
          ∫ x in (-1 : ℝ)..1,
            |iteratedDeriv (r + 1) (fun x : ℝ ↦ (Polynomial.legendre r).eval x) x|) := by
  have hcoeff := legendreCoeffIcc_legendre_self r
  have hderiv :
      iteratedDeriv (r + 1) (fun x : ℝ ↦ (Polynomial.legendre r).eval x) = 0 := by
    have hnat : (Polynomial.legendre r).natDegree < r + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_legendre r).le
    have hpoly : (Polynomial.derivative^[r + 1]) (Polynomial.legendre r) = 0 :=
      Polynomial.iterate_derivative_eq_zero hnat
    ext x
    rw [iteratedDeriv_polynomial_eval, hpoly]
    simp
  rw [hcoeff, abs_one, hderiv]
  simp only [Pi.zero_apply, abs_zero, intervalIntegral.integral_zero, mul_zero]
  norm_num

end TheoremThree

end Papers.arxiv_2207_13477

end
