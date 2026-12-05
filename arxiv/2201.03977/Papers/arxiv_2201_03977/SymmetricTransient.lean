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

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2201_03977.GeneratingFunction
public import Papers.arxiv_2201_03977.SpectralPoly

import PaperLib.Analysis.LaplaceTransform.AbelianTheorem
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetric Transient State Probabilities (`arXiv:2201.03977v1`, Section 3)

Closed-form transient state probabilities $p(0, t)$ and $p(r, t)$ ($1 \le r \le N$) of the
symmetric ($\lambda = \mu$) continuous-time multi-type Ehrenfest process via Lerch Laplace
inversion of $H(\eta) = 2 Q(\eta) / P(\eta)$ and hypergeometric polynomial coefficient extraction
from $F(z, t)$, together with the explicit $N = 1$ two-state specialization.

## Source correspondence
Corresponds to `paper_arxiv.tex` (`arXiv:2201.03977v1`), Section 3:
* , , : `polyPResidueRatio`,
  `symmEmptyStatProb`, `symmEmptyStatProb_eq_gamma`, `marginalProb_zero_eq_sum_polyPResidueRatio`,
  `marginalProb_zero_eq_of_eq`, `tendsto_marginalProb_zero_atTop_symmEmptyStatProb`.
* , : `marginalProb_pos_eq_of_eq`,
  `marginalProb_zero_one_eq_of_eq`, `marginalProb_one_one_eq_of_eq`.
-/

public section
noncomputable section

namespace Papers.arxiv_2201_03977

open Filter MeasureTheory Set Polynomial
open scoped BigOperators Topology Nat

section EmptyStateTransient

/-- Spectral residue ratio $R(\alpha_k) = Q(\alpha_k) / \beta_k$ at the $k$-th root of $P$. -/
def polyPResidueRatio (N : ℕ) (mu : ℝ) (k : Fin (N + 1)) : ℝ :=
  (polyQ N mu).eval (polyPRoots N mu k) / polyPResidueDenom N mu k

/-- Definitional expansion of `polyPResidueRatio`. -/
theorem polyPResidueRatio_def (N : ℕ) (mu : ℝ) (k : Fin (N + 1)) :
    polyPResidueRatio N mu k =
      (polyQ N mu).eval (polyPRoots N mu k) / polyPResidueDenom N mu k := by rfl

/-- Stationary empty-state probability $\rho(0) = \frac{2 \binom{2N}{N}}{\binom{2N}{N} + 4^N}$ in
the symmetric case $\lambda = \mu$. -/
def symmEmptyStatProb (N : ℕ) : ℝ :=
  2 * (Nat.choose (2 * N) N : ℝ) / ((Nat.choose (2 * N) N : ℝ) + (4 : ℝ) ^ N)

/-- Definitional expansion of `symmEmptyStatProb`. -/
theorem symmEmptyStatProb_def (N : ℕ) :
    symmEmptyStatProb N =
      2 * (Nat.choose (2 * N) N : ℝ) / ((Nat.choose (2 * N) N : ℝ) + (4 : ℝ) ^ N) := by rfl

/-- Gamma-function representation $\rho(0) = \frac{2}{1 + \sqrt{\pi} N! / \Gamma(N + 1/2)}$. -/
theorem symmEmptyStatProb_eq_gamma (N : ℕ) :
    symmEmptyStatProb N =
      2 / (1 + Real.sqrt Real.pi * (N.factorial : ℝ) / Real.Gamma ((N : ℝ) + 1 / 2)) := by
  rw [symmEmptyStatProb_def, two_mul_choose_div_eq_gamma]

/-- Zero-mode evaluation $2 R(\alpha_0) = \rho(0)$ when $0 < \mu$. -/
theorem two_mul_polyPResidueRatio_zero {N : ℕ} {mu : ℝ} (hmu : 0 < mu) :
    2 * polyPResidueRatio N mu 0 = symmEmptyStatProb N := by
  rw [polyPResidueRatio_def, polyPRoots_zero hmu, ← mul_div_assoc,
    two_mul_polyQ_zero_div_polyPResidueDenom_zero hmu, symmEmptyStatProb_def]

/-- Full modal sum $p(0, t) = \sum_{k=0}^N 2 R(\alpha_k) e^{\alpha_k t}$ for $\lambda = \mu > 0$
and $t \ge 0$, proved by Lerch uniqueness of the Laplace transform. -/
theorem marginalProb_zero_eq_sum_polyPResidueRatio {N : ℕ} {mu : ℝ} (hmu : 0 < mu)
    {t : ℝ} (ht : 0 ≤ t) :
    marginalProb N mu mu 0 t =
      ∑ k : Fin (N + 1), 2 * polyPResidueRatio N mu k * Real.exp (polyPRoots N mu k * t) := by
  let g : ℝ → ℝ := fun s ↦
    ∑ k : Fin (N + 1), 2 * polyPResidueRatio N mu k * Real.exp (polyPRoots N mu k * s)
  have hf_cont : Continuous (marginalProb N mu mu 0) := continuous_marginalProb N mu mu 0
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hsum_int : ∀ (u : Finset (Fin (N + 1))) {η : ℝ}, 0 < η → IntegrableOn (fun s ↦ ∑ k ∈ u,
      2 * polyPResidueRatio N mu k * Real.exp (-((η - polyPRoots N mu k) * s))) (Set.Ioi 0) :=
    fun u η hη ↦ by
      induction u using Finset.induction_on with
      | empty => simp
      | insert k u hku ih =>
        have hk : IntegrableOn (fun s ↦ 2 * polyPResidueRatio N mu k *
            Real.exp (-((η - polyPRoots N mu k) * s))) (Set.Ioi 0) :=
          (integrableOn_exp_neg_mul_Ioi
            (by linarith [polyPRoots_nonpos hmu k] : 0 < η - polyPRoots N mu k)).const_mul _
        exact (hk.add ih).congr_fun (fun s _ ↦ by simp [Finset.sum_insert hku]) measurableSet_Ioi
  have hg_int : ∀ η > 0, IntegrableOn (fun s ↦ Real.exp (-(η * s)) * g s) (Set.Ioi 0) :=
    fun η hη ↦ (hsum_int Finset.univ hη).congr_fun (fun s _ ↦ by
      dsimp [g]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_left_comm, ← Real.exp_add]; congr 2; ring) measurableSet_Ioi
  have hlap : ∀ η ≥ (1 : ℝ), ∫ s in Set.Ioi 0, Real.exp (-(η * s)) * marginalProb N mu mu 0 s =
      ∫ s in Set.Ioi 0, Real.exp (-(η * s)) * g s := fun η hη1 ↦ by
    have hη : 0 < η := by linarith
    have hlhs : (∫ s in Set.Ioi 0, Real.exp (-(η * s)) * marginalProb N mu mu 0 s) =
        laplaceEmptyProb N mu mu η := by
      rw [laplaceEmptyProb_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [neg_mul]
    have hrhs : (∫ s in Set.Ioi 0, Real.exp (-(η * s)) * g s) = ∑ k : Fin (N + 1),
        (2 * (polyQ N mu).eval (polyPRoots N mu k) / polyPResidueDenom N mu k) /
          (η - polyPRoots N mu k) := by
      have hpoint : ∀ s : ℝ, Real.exp (-(η * s)) * g s = ∑ k : Fin (N + 1),
          (2 * polyPResidueRatio N mu k) * Real.exp (-((η - polyPRoots N mu k) * s)) := fun s ↦ by
        dsimp [g]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_left_comm, ← Real.exp_add]; congr 2; ring
      simp_rw [hpoint]; rw [integral_finsetSum Finset.univ fun k _ ↦ (integrableOn_exp_neg_mul_Ioi
        (by linarith [polyPRoots_nonpos hmu k] : 0 < η - polyPRoots N mu k)).const_mul _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, integral_exp_neg_mul_Ioi
        (by linarith [polyPRoots_nonpos hmu k] : 0 < η - polyPRoots N mu k), polyPResidueRatio_def]
      ring
    rw [hlhs, hrhs, laplaceEmptyProb_eq_two_mul_polyQ_div_polyP N hmu hη,
      two_mul_polyQ_div_polyP_eq_sum hmu (polyP_eval_pos_of_pos hmu hη).ne']
  have heq_Ioi : Set.EqOn (marginalProb N mu mu 0) g (Set.Ioi 0) :=
    eq_of_laplace_eq_of_continuousOn hf_cont.continuousOn hg_cont.continuousOn
      ((integrableOn_laplaceEmptyProb (N := N) hmu.le hmu.le one_pos).congr_fun
        (fun s _ ↦ by dsimp; rw [neg_mul]) measurableSet_Ioi) (hg_int 1 one_pos) hlap
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact @tendsto_nhds_unique _ _ _ _ _ (𝓝[>] (0 : ℝ)) _ _ (nhdsWithin_Ioi_neBot le_rfl)
      hf_cont.continuousWithinAt
      (hg_cont.continuousWithinAt.congr'
        (eventually_nhdsWithin_of_forall fun s hs ↦ (heq_Ioi hs).symm))
  · exact heq_Ioi ht_pos

/-- Transient empty-state probability
$p(0, t) = \rho(0) + 2 \sum_{k=1}^N \frac{Q(\alpha_k)}{\beta_k} e^{\alpha_k t}$ for
$\lambda = \mu > 0$ and $t \ge 0$. -/
theorem marginalProb_zero_eq_of_eq {N : ℕ} {mu : ℝ} (hmu : 0 < mu) {t : ℝ} (ht : 0 ≤ t) :
    marginalProb N mu mu 0 t = symmEmptyStatProb N + 2 * ∑ k : Fin N,
      (polyQ N mu).eval (polyPRoots N mu k.succ) / polyPResidueDenom N mu k.succ *
        Real.exp (polyPRoots N mu k.succ * t) := by
  rw [marginalProb_zero_eq_sum_polyPResidueRatio hmu ht, Fin.sum_univ_succ, polyPRoots_zero hmu,
    zero_mul, Real.exp_zero, mul_one, two_mul_polyPResidueRatio_zero hmu, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [polyPResidueRatio_def, mul_assoc]

/-- Asymptotic convergence $\lim_{t \to +\infty} p(0, t) = \rho(0)$ when $\lambda = \mu > 0$. -/
theorem tendsto_marginalProb_zero_atTop_symmEmptyStatProb {N : ℕ} {mu : ℝ} (hmu : 0 < mu) :
    Tendsto (marginalProb N mu mu 0) atTop (𝓝 (symmEmptyStatProb N)) := by
  have hsum_zero : ∀ u : Finset (Fin N), Tendsto (fun t : ℝ ↦ ∑ k ∈ u,
      (polyQ N mu).eval (polyPRoots N mu k.succ) / polyPResidueDenom N mu k.succ *
        Real.exp (polyPRoots N mu k.succ * t)) atTop (𝓝 0) := fun u ↦ by
    induction u using Finset.induction_on with
    | empty => simp
    | insert k u hku ih =>
      have hpos : 0 < -polyPRoots N mu k.succ := neg_pos.mpr (polyPRoots_succ_neg hmu k)
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (polyPRoots N mu k.succ * t)) atTop (𝓝 0) :=
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (Tendsto.const_mul_atTop hpos tendsto_id)).congr fun t ↦ by dsimp; congr 1; ring
      simpa [Finset.sum_insert hku] using (hexp.const_mul _).add ih
  have hdec : Tendsto (fun t : ℝ ↦ symmEmptyStatProb N + 2 * ∑ k : Fin N,
      (polyQ N mu).eval (polyPRoots N mu k.succ) / polyPResidueDenom N mu k.succ *
        Real.exp (polyPRoots N mu k.succ * t)) atTop (𝓝 (symmEmptyStatProb N)) := by
    simpa using tendsto_const_nhds.add ((hsum_zero Finset.univ).const_mul 2)
  exact hdec.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
                        exact (marginalProb_zero_eq_of_eq hmu ht).symm)

end EmptyStateTransient

section InteriorStateTransient

private lemma sum_coeff_eq {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (b : ℕ) :
    (∑ i ∈ s, f i).coeff b = ∑ i ∈ s, (f i).coeff b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih => rw [Finset.sum_insert his, Finset.sum_insert his, coeff_add, ih]

private lemma sum_eval_eq {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (z : ℝ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by rw [← coe_evalRingHom, map_sum]

private lemma coeff_X_add_one_pow_real (n b : ℕ) :
    ((X + 1 : Polynomial ℝ) ^ n).coeff b = (n.choose b : ℝ) := by
  rw [add_pow, sum_coeff_eq]
  have hterm : ∀ k : ℕ,
      (X ^ k * (1 : Polynomial ℝ) ^ (n - k) * (n.choose k : Polynomial ℝ)).coeff b =
        if b = k then (n.choose k : ℝ) else 0 := fun k ↦ by
    rw [one_pow, mul_one, mul_comm, ← C_eq_natCast, coeff_C_mul, coeff_X_pow]; split_ifs <;> simp
  simp_rw [hterm]
  by_cases hbn : b ≤ n
  · rw [Finset.sum_eq_single b (fun k _ hkb ↦ by simp [hkb.symm])
      (fun hb ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hbn)) hb)]; simp
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hbn), Nat.cast_zero]
    exact Finset.sum_eq_zero fun k hk ↦ by
      simp [show b ≠ k by have := Finset.mem_range.mp hk; omega]

private lemma coeff_comp_neg_X (P : Polynomial ℝ) (a : ℕ) :
    (P.comp (-X)).coeff a = (-1 : ℝ) ^ a * P.coeff a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq, mul_add]
  | monomial n c =>
    have hneg1 : (-1 : Polynomial ℝ) ^ n = C ((-1 : ℝ) ^ n) := by rw [map_pow, map_neg, map_one]
    rw [monomial_comp, neg_pow, hneg1, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow,
      coeff_monomial]
    by_cases hna : n = a
    · subst hna; simp [mul_comm]
    · simp [Ne.symm hna]

private lemma coeff_X_add_one_pow_mul_X_sub_one_pow {M b m : ℕ} (hb1 : 1 ≤ b) (hbM : b ≤ M)
    (hmM : m ≤ M) :
    ((X + 1) ^ (M - m) * (X - 1) ^ m : Polynomial ℝ).coeff b =
      (M.choose b : ℝ) *
        ordinaryHypergeometric (-(m : ℝ)) (-((M - b : ℕ) : ℝ)) (-(M : ℝ)) (2 : ℝ) := by
  have hexp : ((X + 1) ^ (M - m) * (X - 1) ^ m : Polynomial ℝ) =
      ∑ i ∈ Finset.range (m + 1), C ((-2 : ℝ) ^ i * (m.choose i : ℝ)) * (X + 1) ^ (M - i) := by
    rw [show (X - 1 : Polynomial ℝ) = C (-2) + (X + 1) by rw [map_neg, map_ofNat]; ring,
      add_pow (C (-2)) (X + 1) m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← C_eq_natCast, ← C_pow, show (X + 1 : Polynomial ℝ) ^ (M - m) *
      (C ((-2 : ℝ) ^ i) * (X + 1) ^ (m - i) * C (m.choose i : ℝ)) =
      (C ((-2 : ℝ) ^ i) * C (m.choose i : ℝ)) * ((X + 1) ^ (M - m) * (X + 1) ^ (m - i)) by ring,
      ← C_mul, ← pow_add, show M - m + (m - i) = M - i by omega]
  rw [hexp, sum_coeff_eq, Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_choose,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_C_mul, coeff_X_add_one_pow_real]
  have hifac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hp1' : (ascPochhammer ℝ i).eval (-((M - b : ℕ) : ℝ)) =
      (-1 : ℝ) ^ i * ((M - b).choose i : ℝ) * (i.factorial : ℝ) :=
    (div_eq_iff hifac).mp (Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (M - b) i)
  have hp2' : (ascPochhammer ℝ i).eval (-(M : ℝ)) =
      (-1 : ℝ) ^ i * (M.choose i : ℝ) * (i.factorial : ℝ) :=
    (div_eq_iff hifac).mp (Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial M i)
  have hneg2 : (-2 : ℝ) ^ i = (-1 : ℝ) ^ i * (2 : ℝ) ^ i := by rw [← mul_pow]; congr 1; ring
  by_cases hib : i ≤ M - b
  · have hMci_ne : (M.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hsign_ne : (-1 : ℝ) ^ i ≠ 0 := pow_ne_zero i (by norm_num)
    have hcomb : (M.choose i : ℝ) * ((M - i).choose b : ℝ) =
        (M.choose b : ℝ) * ((M - b).choose i : ℝ) := by
      have hcm := Nat.choose_mul (n := M) (k := M - i) (s := b) (by omega)
      rw [Nat.choose_symm (by omega : i ≤ M), show M - i - b = M - b - i by omega,
        Nat.choose_symm (by omega : i ≤ M - b)] at hcm
      exact_mod_cast hcm
    have hdiv : (ascPochhammer ℝ i).eval (-((M - b : ℕ) : ℝ)) /
        (ascPochhammer ℝ i).eval (-(M : ℝ)) = ((M - b).choose i : ℝ) / (M.choose i : ℝ) := by
      rw [hp1', hp2']; field_simp [hifac, hsign_ne]
    have hq : ((M - b).choose i : ℝ) / (M.choose i : ℝ) * (M.choose b : ℝ) =
        ((M - i).choose b : ℝ) := by rw [div_mul_eq_mul_div, div_eq_iff hMci_ne]; linarith [hcomb]
    rw [hdiv, hneg2, ← hq]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : M - i < b),
      hp1', Nat.choose_eq_zero_of_lt (by omega : M - b < i)]; simp

private lemma coeff_even_rev {N r j : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N) (hj : j < N) :
    ((X + 1) ^ (2 * j) * (X - 1) ^ (2 * N - 2 * j) : Polynomial ℝ).coeff (N + r) =
      (-1 : ℝ) ^ (N - r) * ((2 * N).choose (N + r) : ℝ) *
        ordinaryHypergeometric (-2 * (j : ℝ)) (-(N : ℝ) + (r : ℝ)) (-2 * (N : ℝ)) (2 : ℝ) := by
  let P : Polynomial ℝ := (X + 1) ^ (2 * j) * (X - 1) ^ (2 * N - 2 * j)
  have hcomp : P.comp (-X) = (X + 1) ^ (2 * N - 2 * j) * (X - 1) ^ (2 * j) := by
    dsimp [P]; rw [mul_comp, pow_comp, pow_comp, add_comp, sub_comp, X_comp, one_comp,
      show (-X + 1 : Polynomial ℝ) = -(X - 1) by ring,
      show (-X - 1 : Polynomial ℝ) = -(X + 1) by ring,
      neg_pow, neg_pow, show 2 * N - 2 * j = 2 * (N - j) by omega]
    simp only [pow_mul, neg_one_sq, one_pow, one_mul]; ring
  have hsign : (-1 : ℝ) ^ (N + r) = (-1 : ℝ) ^ (N - r) := by
    rw [show N + r = (N - r) + 2 * r by omega, pow_add, pow_mul]; simp
  have hcoef : P.coeff (N + r) = (-1 : ℝ) ^ (N - r) * (P.comp (-X)).coeff (N + r) := by
    rw [coeff_comp_neg_X, ← mul_assoc, ← hsign, ← pow_add, ← two_mul, pow_mul]; simp
  rw [show ((X + 1) ^ (2 * j) * (X - 1) ^ (2 * N - 2 * j) : Polynomial ℝ) = P from rfl,
    hcoef, hcomp, coeff_X_add_one_pow_mul_X_sub_one_pow (by omega) (by omega) (by omega),
    show -(((2 * j : ℕ) : ℝ)) = -2 * (j : ℝ) by push_cast; ring,
    show -(((2 * N - (N + r) : ℕ) : ℝ)) = -(N : ℝ) + (r : ℝ) by
      rw [show 2 * N - (N + r) = N - r by omega, Nat.cast_sub hrN]; ring,
    show -(((2 * N : ℕ) : ℝ)) = -2 * (N : ℝ) by push_cast; ring]; ring

private lemma coeff_odd_rev {N r j : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N) (hj : j < N) :
    (-((X + 1) * ((X + 1) ^ (2 * j) * (X - 1) ^ (2 * N - 1 - 2 * j))) :
        Polynomial ℝ).coeff (N + r) =
      (-1 : ℝ) ^ (N - r) * (((2 * N - 1).choose (N + r) : ℝ) *
          ordinaryHypergeometric (-2 * (j : ℝ)) (-(N : ℝ) + (r : ℝ) + 1)
            (-2 * (N : ℝ) + 1) (2 : ℝ) -
        ((2 * N - 1).choose (N + r - 1) : ℝ) *
          ordinaryHypergeometric (-2 * (j : ℝ)) (-(N : ℝ) + (r : ℝ))
            (-2 * (N : ℝ) + 1) (2 : ℝ)) := by
  let P₁ : Polynomial ℝ := (X + 1) ^ (2 * j) * (X - 1) ^ (2 * N - 1 - 2 * j)
  have hcomp : P₁.comp (-X) = -((X + 1) ^ (2 * N - 1 - 2 * j) * (X - 1) ^ (2 * j)) := by
    dsimp [P₁]; rw [mul_comp, pow_comp, pow_comp, add_comp, sub_comp, X_comp, one_comp,
      show (-X + 1 : Polynomial ℝ) = -(X - 1) by ring,
      show (-X - 1 : Polynomial ℝ) = -(X + 1) by ring,
      neg_pow, neg_pow, show 2 * N - 1 - 2 * j = 2 * (N - 1 - j) + 1 by omega]
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]; ring
  have hmul : (-((X + 1) * P₁)).coeff (N + r) = -(P₁.coeff (N + r - 1) + P₁.coeff (N + r)) := by
    conv_lhs => rw [show N + r = (N + r - 1) + 1 by omega]
    rw [coeff_neg, add_mul, one_mul, coeff_add, coeff_X_mul, show N + r - 1 + 1 = N + r by omega]
  have h1 : -(((2 * j : ℕ) : ℝ)) = -2 * (j : ℝ) := by push_cast; ring
  have h3 : -(((2 * N - 1 : ℕ) : ℝ)) = -2 * (N : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * N)]; push_cast; ring
  have hc_sub : P₁.coeff (N + r - 1) = (-1 : ℝ) ^ (N - r) * ((2 * N - 1).choose (N + r - 1) : ℝ) *
      ordinaryHypergeometric (-2 * (j : ℝ)) (-(N : ℝ) + (r : ℝ)) (-2 * (N : ℝ) + 1) (2 : ℝ) := by
    have hc := coeff_comp_neg_X P₁ (N + r - 1)
    rw [hcomp, coeff_neg, show 2 * N - 1 - 2 * j = (2 * N - 1) - 2 * j from rfl,
      coeff_X_add_one_pow_mul_X_sub_one_pow (by omega) (by omega) (by omega), h1,
      show -(((2 * N - 1 - (N + r - 1) : ℕ) : ℝ)) = -(N : ℝ) + (r : ℝ) by
        rw [show 2 * N - 1 - (N + r - 1) = N - r by omega, Nat.cast_sub hrN]; ring, h3] at hc
    have hsign : (-1 : ℝ) ^ (N + r - 1) * (-1 : ℝ) = (-1 : ℝ) ^ (N - r) := by
      rw [← pow_succ, show N + r - 1 + 1 = (N - r) + 2 * r by omega, pow_add, pow_mul]; simp
    have hsq : (-1 : ℝ) ^ (N + r - 1) * (-1 : ℝ) ^ (N + r - 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    calc P₁.coeff (N + r - 1)
        = (-1 : ℝ) ^ (N + r - 1) * ((-1 : ℝ) ^ (N + r - 1) * P₁.coeff (N + r - 1)) := by
          rw [← mul_assoc, hsq, one_mul]
      _ = ((-1 : ℝ) ^ (N + r - 1) * (-1)) * (((2 * N - 1).choose (N + r - 1) : ℝ) *
            ordinaryHypergeometric (-2 * (j : ℝ)) (-(N : ℝ) + (r : ℝ))
              (-2 * (N : ℝ) + 1) (2 : ℝ)) := by rw [← hc]; ring
      _ = _ := by rw [hsign]; ring
  have hc_top : P₁.coeff (N + r) = -((-1 : ℝ) ^ (N - r) * ((2 * N - 1).choose (N + r) : ℝ) *
      ordinaryHypergeometric (-2 * (j : ℝ)) (-(N : ℝ) + (r : ℝ) + 1)
        (-2 * (N : ℝ) + 1) (2 : ℝ)) := by
    by_cases hr_eq : r = N
    · rw [hr_eq]
      have hdeg : P₁.natDegree < N + N := by
        dsimp [P₁]; refine (natDegree_mul_le.trans ?_).trans_lt (show 2 * N - 1 < N + N by omega)
        have hd1 : ((X + 1 : Polynomial ℝ) ^ (2 * j)).natDegree ≤ 2 * j :=
          natDegree_pow_le.trans
            (by rw [show (1 : Polynomial ℝ) = C 1 from rfl, natDegree_X_add_C]; omega)
        have hd2 : ((X - 1 : Polynomial ℝ) ^ (2 * N - 1 - 2 * j)).natDegree ≤ 2 * N - 1 - 2 * j :=
          natDegree_pow_le.trans
            (by rw [show (1 : Polynomial ℝ) = C 1 from rfl, natDegree_X_sub_C]; omega)
        omega
      rw [coeff_eq_zero_of_natDegree_lt hdeg,
        Nat.choose_eq_zero_of_lt (by omega : 2 * N - 1 < N + N)]; simp
    · have hc := coeff_comp_neg_X P₁ (N + r)
      have hsign : (-1 : ℝ) ^ (N + r) = (-1 : ℝ) ^ (N - r) := by
        rw [show N + r = (N - r) + 2 * r by omega, pow_add, pow_mul]; simp
      rw [hcomp, coeff_neg, show 2 * N - 1 - 2 * j = (2 * N - 1) - 2 * j from rfl,
        coeff_X_add_one_pow_mul_X_sub_one_pow (by omega) (by omega) (by omega), h1,
        show -(((2 * N - 1 - (N + r) : ℕ) : ℝ)) = -(N : ℝ) + (r : ℝ) + 1 by
          rw [show 2 * N - 1 - (N + r) = N - r - 1 by omega,
            Nat.cast_sub (by omega : 1 ≤ N - r), Nat.cast_sub hrN]; push_cast; ring,
        h3, hsign] at hc
      have hsq : (-1 : ℝ) ^ (N - r) * (-1 : ℝ) ^ (N - r) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; simp
      calc P₁.coeff (N + r)
          = (-1 : ℝ) ^ (N - r) * ((-1 : ℝ) ^ (N - r) * P₁.coeff (N + r)) := by
            rw [← mul_assoc, hsq, one_mul]
        _ = _ := by rw [← hc]; ring
  rw [show (-((X + 1) * ((X + 1) ^ (2 * j) * (X - 1) ^ (2 * N - 1 - 2 * j))) :
      Polynomial ℝ) = -((X + 1) * P₁) from rfl, hmul, hc_sub, hc_top]; ring

private lemma integral_exp_abs_sub {a c : ℝ} (hne : a ≠ c) (t : ℝ) :
    ∫ y in (0 : ℝ)..t, Real.exp (-a * y) * Real.exp (-c * (t - y)) =
      -(Real.exp (-a * t) - Real.exp (-c * t)) / (a - c) := by
  have hsub : a - c ≠ 0 := sub_ne_zero.mpr hne
  let F : ℝ → ℝ := fun y ↦ -(1 / (a - c)) * Real.exp (-a * y - c * (t - y))
  have hd : ∀ y ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt F (Real.exp (-a * y) * Real.exp (-c * (t - y))) y := fun y _ ↦ by
    have hl : HasDerivAt (fun u ↦ -a * u - c * (t - u)) (-(a - c)) y :=
      (((hasDerivAt_id' y).const_mul (-a)).sub
        (((hasDerivAt_const y t).sub (hasDerivAt_id' y)).const_mul c)).congr_deriv (by ring)
    refine (hl.exp.const_mul (-(1 / (a - c)))).congr_deriv ?_
    rw [show -a * y - c * (t - y) = -a * y + -c * (t - y) by ring, Real.exp_add]; field_simp [hsub]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun y ↦
    Real.exp (-a * y) * Real.exp (-c * (t - y))).intervalIntegrable 0 t)]
  dsimp [F]; simp only [sub_self, sub_zero, mul_zero, zero_sub]; field_simp [hsub]; ring

/-- Transient interior state probability $p(r, t)$ ($1 \le r \le N$) in the symmetric case
$\lambda = \mu > 0$ for all $t \ge 0$. -/
theorem marginalProb_pos_eq_of_eq {N : ℕ} {mu : ℝ} (hmu : 0 < mu) (r : Fin (N + 1))
    (hr : 1 ≤ r.val) {t : ℝ} (ht : 0 ≤ t) :
    marginalProb N mu mu r t =
      (1 / (4 : ℝ) ^ N) * ((2 * N).choose (N + r.val) : ℝ) *
        (∑ l ∈ Finset.range (N + 1),
          (N.choose l : ℝ) * (-Real.exp (-4 * mu * t)) ^ l *
            ordinaryHypergeometric (-2 * (l : ℝ)) (-(N : ℝ) + (r.val : ℝ)) (-2 * (N : ℝ))
              (2 : ℝ)) +
      (mu * (N : ℝ) / (2 : ℝ) ^ (2 * N - 2)) * (-1 : ℝ) ^ (N - r.val) *
        ∑ j ∈ Finset.range N, ((N - 1).choose j : ℝ) * (-1 : ℝ) ^ (N - 1 - j) *
          (((2 * N - 1).choose (N + r.val) : ℝ) *
              ordinaryHypergeometric (-2 * (j : ℝ)) (-(N : ℝ) + (r.val : ℝ) + 1)
                (-2 * (N : ℝ) + 1) (2 : ℝ) -
            ((2 * N - 1).choose (N + r.val - 1) : ℝ) *
              ordinaryHypergeometric (-2 * (j : ℝ)) (-(N : ℝ) + (r.val : ℝ))
                (-2 * (N : ℝ) + 1) (2 : ℝ)) *
          ((∑ k : Fin (N + 1),
              polyPResidueRatio N mu k * Real.exp (-|polyPRoots N mu k| * t) /
                (|polyPRoots N mu k| - 2 * mu * (2 * (N : ℝ) - 1 - 2 * (j : ℝ)))) -
            Real.exp (-2 * mu * t * (2 * (N : ℝ) - 1 - 2 * (j : ℝ))) *
              ∑ k : Fin (N + 1),
                polyPResidueRatio N mu k /
                  (|polyPRoots N mu k| - 2 * mu * (2 * (N : ℝ) - 1 - 2 * (j : ℝ)))) +
      (mu * (N : ℝ) / (2 : ℝ) ^ (2 * N - 2)) * (-1 : ℝ) ^ (N - r.val) *
        ((2 * N).choose (N + r.val) : ℝ) *
        ∑ j ∈ Finset.range N, ((N - 1).choose j : ℝ) * (-1 : ℝ) ^ (N - 1 - j) *
          ordinaryHypergeometric (-2 * (j : ℝ)) (-(N : ℝ) + (r.val : ℝ)) (-2 * (N : ℝ)) (2 : ℝ) *
          ((∑ k : Fin (N + 1),
              polyPResidueRatio N mu k * Real.exp (-|polyPRoots N mu k| * t) /
                (|polyPRoots N mu k| - 4 * mu * ((N : ℝ) - (j : ℝ)))) -
            Real.exp (-4 * mu * t * ((N : ℝ) - (j : ℝ))) *
              ∑ k : Fin (N + 1),
                polyPResidueRatio N mu k /
                  (|polyPRoots N mu k| - 4 * mu * ((N : ℝ) - (j : ℝ)))) := by
  have hrN : r.val ≤ N := Nat.le_of_lt_succ r.isLt
  have hN1 : 1 ≤ N := le_trans hr hrN
  let cA : ℕ → ℝ := fun j ↦ 2 * mu * (2 * (N : ℝ) - 1 - 2 * (j : ℝ))
  let cB : ℕ → ℝ := fun j ↦ 4 * mu * ((N : ℝ) - (j : ℝ))
  let S : ℝ → ℝ := fun c ↦
    (∑ k : Fin (N + 1), polyPResidueRatio N mu k * Real.exp (-|polyPRoots N mu k| * t) /
        (|polyPRoots N mu k| - c)) -
      Real.exp (-c * t) * ∑ k : Fin (N + 1), polyPResidueRatio N mu k / (|polyPRoots N mu k| - c)
  let Plhs : Polynomial ℝ := ∑ k : Fin (N + 1), C (marginalProb N mu mu k t) * X ^ (N + k.val)
  let P₀ : Polynomial ℝ := C (1 / (4 : ℝ) ^ N) * ∑ l ∈ Finset.range (N + 1),
    C ((N.choose l : ℝ) * (-Real.exp (-4 * mu * t)) ^ l) *
      ((X + 1) ^ (2 * N - 2 * l) * (X - 1) ^ (2 * l))
  let PA : Polynomial ℝ := C (mu * (N : ℝ) / (2 : ℝ) ^ (2 * N - 2)) *
    ∑ j ∈ Finset.range N, C (((N - 1).choose j : ℝ) * (-1 : ℝ) ^ (N - 1 - j) * S (cA j)) *
      (-((X + 1) * ((X + 1) ^ (2 * j) * (X - 1) ^ (2 * N - 1 - 2 * j))))
  let PB : Polynomial ℝ := C (mu * (N : ℝ) / (2 : ℝ) ^ (2 * N - 2)) *
    ∑ j ∈ Finset.range N, C (((N - 1).choose j : ℝ) * (-1 : ℝ) ^ (N - 1 - j) * S (cB j)) *
      ((X + 1) ^ (2 * j) * (X - 1) ^ (2 * N - 2 * j))
  have hS_int : ∀ (c : ℝ), (∀ k : Fin (N + 1), |polyPRoots N mu k| ≠ c) →
      (∫ y in (0 : ℝ)..t, marginalProb N mu mu 0 y * Real.exp (-c * (t - y))) = -2 * S c :=
    fun c hc_ne ↦ by
      have hcongr : (∫ y in (0 : ℝ)..t, marginalProb N mu mu 0 y * Real.exp (-c * (t - y))) =
          ∫ y in (0 : ℝ)..t, ∑ k : Fin (N + 1), 2 * polyPResidueRatio N mu k *
            (Real.exp (-|polyPRoots N mu k| * y) * Real.exp (-c * (t - y))) :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [Set.uIcc_of_le ht] at hy
          rw [marginalProb_zero_eq_sum_polyPResidueRatio hmu hy.1, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [abs_of_nonpos (polyPRoots_nonpos hmu k), neg_neg]; ring
      rw [hcongr, intervalIntegral.integral_finsetSum fun k _ ↦
        (by fun_prop : Continuous _).intervalIntegrable 0 t]
      have hterm : ∀ k : Fin (N + 1),
          (∫ y in (0 : ℝ)..t, 2 * polyPResidueRatio N mu k *
              (Real.exp (-|polyPRoots N mu k| * y) * Real.exp (-c * (t - y)))) =
            -2 * (polyPResidueRatio N mu k * Real.exp (-|polyPRoots N mu k| * t) /
                (|polyPRoots N mu k| - c) -
              Real.exp (-c * t) * (polyPResidueRatio N mu k / (|polyPRoots N mu k| - c))) :=
        fun k ↦ by
          rw [intervalIntegral.integral_const_mul, integral_exp_abs_sub (hc_ne k) t]
          field_simp [sub_ne_zero.mpr (hc_ne k)]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  have hcA_ne : ∀ j ∈ Finset.range N, ∀ k : Fin (N + 1), |polyPRoots N mu k| ≠ cA j :=
    fun j hj k ↦ by
      have hjN : j < N := Finset.mem_range.mp hj
      dsimp [cA]; rw [show 2 * (N : ℝ) - 1 - 2 * (j : ℝ) = ((2 * N - 1 - 2 * j : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 2 * j ≤ 2 * N - 1),
          Nat.cast_sub (by omega : 1 ≤ 2 * N)]; push_cast; ring]
      exact abs_polyPRoots_ne_two_mu_mul_nat hmu k (by omega)
  have hcB_ne : ∀ j ∈ Finset.range N, ∀ k : Fin (N + 1), |polyPRoots N mu k| ≠ cB j :=
    fun j hj k ↦ by
      have hjN : j < N := Finset.mem_range.mp hj
      rw [show cB j = 2 * mu * ((2 * (N - j) : ℕ) : ℝ) by
        dsimp [cB]; rw [Nat.cast_mul, Nat.cast_sub hjN.le]; push_cast; ring]
      exact abs_polyPRoots_ne_two_mu_mul_nat hmu k (by omega)
  have hpoly_eq : Plhs = P₀ + PA + PB := Polynomial.funext fun z ↦ by
    have hPlhs_z : Plhs.eval z = z ^ N * probGenFun N mu mu z t := by
      dsimp [Plhs]; rw [sum_eval_eq, probGenFun_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [eval_mul, eval_C, eval_pow, eval_X, pow_add]; ring
    have hP₀_z : P₀.eval z = (((mu * (z - 1) + (z * mu + mu) * Real.exp (t * (mu + mu))) *
          (mu * (1 - z) + (z * mu + mu) * Real.exp (t * (mu + mu)))) ^ N) /
        ((mu + mu) ^ (2 * N) * Real.exp (2 * (N : ℝ) * t * (mu + mu))) := by
      dsimp [P₀]; rw [eval_mul, eval_C, sum_eval_eq]
      have hbin : (((z + 1) ^ 2 + (-Real.exp (-4 * mu * t)) * (z - 1) ^ 2) ^ N) =
          ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * (-Real.exp (-4 * mu * t)) ^ l *
            ((z + 1) ^ (2 * N - 2 * l) * (z - 1) ^ (2 * l)) := by
        rw [add_comm, add_pow]; refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlN : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * (N - l) = 2 * N - 2 * l by omega]; ring
      have heval_sum : (∑ x ∈ Finset.range (N + 1),
          (C ((N.choose x : ℝ) * (-Real.exp (-4 * mu * t)) ^ x) *
            ((X + 1) ^ (2 * N - 2 * x) * (X - 1) ^ (2 * x))).eval z) =
          ((z + 1) ^ 2 + (-Real.exp (-4 * mu * t)) * (z - 1) ^ 2) ^ N := by
        rw [hbin]; exact Finset.sum_congr rfl fun _ _ ↦ by
          simp only [eval_mul, eval_C, eval_pow, eval_add, eval_sub, eval_X, eval_one]
      have hden : (mu + mu) ^ (2 * N) * Real.exp (2 * (N : ℝ) * t * (mu + mu)) =
          (4 : ℝ) ^ N * (mu ^ 2 * Real.exp (4 * mu * t)) ^ N := by
        rw [show Real.exp (2 * (N : ℝ) * t * (mu + mu)) = Real.exp (4 * mu * t) ^ N by
            rw [← Real.exp_nat_mul]; congr 1; ring,
          show (mu + mu) ^ (2 * N) = (4 : ℝ) ^ N * (mu ^ 2) ^ N by
            rw [show mu + mu = 2 * mu by ring, mul_pow, pow_mul (2 : ℝ) 2 N, pow_mul mu 2 N]
            norm_num, mul_pow]; ring
      have hnum : (mu * (z - 1) + (z * mu + mu) * Real.exp (t * (mu + mu))) *
          (mu * (1 - z) + (z * mu + mu) * Real.exp (t * (mu + mu))) =
          (mu ^ 2 * Real.exp (4 * mu * t)) *
            ((z + 1) ^ 2 + (-Real.exp (-4 * mu * t)) * (z - 1) ^ 2) := by
        calc (mu * (z - 1) + (z * mu + mu) * Real.exp (t * (mu + mu))) *
              (mu * (1 - z) + (z * mu + mu) * Real.exp (t * (mu + mu)))
            = mu ^ 2 * (z + 1) ^ 2 * (Real.exp (t * (mu + mu)) * Real.exp (t * (mu + mu))) -
                mu ^ 2 * (z - 1) ^ 2 * 1 := by ring
          _ = _ := by
              rw [show Real.exp (t * (mu + mu)) * Real.exp (t * (mu + mu)) = Real.exp (4 * mu * t)
                  by rw [← Real.exp_add]; congr 1; ring,
                ← show Real.exp (4 * mu * t) * Real.exp (-4 * mu * t) = 1 by
                  rw [← Real.exp_add]; simp]; ring
      rw [heval_sum, hden, hnum, mul_pow]
      field_simp [(by positivity : (mu ^ 2 * Real.exp (4 * mu * t)) ^ N ≠ 0),
        (by positivity : (4 : ℝ) ^ N ≠ 0)]
    have hInt_z : -((mu * (N : ℝ) * (1 - z) * (mu + mu)) *
          ∫ y in (0 : ℝ)..t, marginalProb N mu mu 0 y * Real.exp (2 * (N : ℝ) * y * (mu + mu)) *
            ((z * mu + mu) * Real.exp ((t - y) * (mu + mu)) - mu * (z - 1)) ^ N *
            ((z * mu + mu) * Real.exp ((t - y) * (mu + mu)) + mu * (z - 1)) ^ (N - 1)) /
          ((mu + mu) ^ (2 * N) * Real.exp (2 * (N : ℝ) * t * (mu + mu))) =
        PA.eval z + PB.eval z := by
      have hint_ker : ∀ y : ℝ, Real.exp (-2 * (N : ℝ) * (t - y) * (mu + mu)) *
            ((z * mu + mu) * Real.exp ((t - y) * (mu + mu)) - mu * (z - 1)) ^ N *
            ((z * mu + mu) * Real.exp ((t - y) * (mu + mu)) + mu * (z - 1)) ^ (N - 1) * (z - 1) =
          mu ^ (2 * N - 1) * ∑ j ∈ Finset.range N, ((N - 1).choose j : ℝ) * (-1 : ℝ) ^ (N - 1 - j) *
            (((z + 1) * ((z + 1) ^ (2 * j) * (z - 1) ^ (2 * N - 1 - 2 * j))) *
                Real.exp (-cA j * (t - y)) -
              ((z + 1) ^ (2 * j) * (z - 1) ^ (2 * N - 2 * j)) *
                Real.exp (-cB j * (t - y))) := fun y ↦ by
        set u := t - y
        have hD : (z * mu + mu) * Real.exp (u * (mu + mu)) - mu * (z - 1) =
            mu * ((z + 1) * Real.exp (2 * mu * u) - (z - 1)) := by
          rw [show u * (mu + mu) = 2 * mu * u by ring]; ring
        have hU : (z * mu + mu) * Real.exp (u * (mu + mu)) + mu * (z - 1) =
            mu * ((z + 1) * Real.exp (2 * mu * u) + (z - 1)) := by
          rw [show u * (mu + mu) = 2 * mu * u by ring]; ring
        have hDN : ((z * mu + mu) * Real.exp (u * (mu + mu)) - mu * (z - 1)) ^ N *
            ((z * mu + mu) * Real.exp (u * (mu + mu)) + mu * (z - 1)) ^ (N - 1) =
            mu ^ (2 * N - 1) * ((z + 1) * Real.exp (2 * mu * u) - (z - 1)) *
              (((z + 1) ^ 2 * Real.exp (4 * mu * u)) + (-(z - 1) ^ 2)) ^ (N - 1) := by
          have hpN : ((z * mu + mu) * Real.exp (u * (mu + mu)) - mu * (z - 1)) ^ N =
              ((z * mu + mu) * Real.exp (u * (mu + mu)) - mu * (z - 1)) *
                ((z * mu + mu) * Real.exp (u * (mu + mu)) - mu * (z - 1)) ^ (N - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hN1, pow_succ']
          rw [hpN, mul_assoc, ← mul_pow, hD, hU,
            show (mu * ((z + 1) * Real.exp (2 * mu * u) - (z - 1))) *
              (mu * ((z + 1) * Real.exp (2 * mu * u) + (z - 1))) =
              mu ^ 2 * (((z + 1) ^ 2 * Real.exp (4 * mu * u)) + (-(z - 1) ^ 2)) by
              rw [show Real.exp (4 * mu * u) = Real.exp (2 * mu * u) * Real.exp (2 * mu * u)
                by rw [← Real.exp_add]; congr 1; ring]; ring,
            mul_pow, ← pow_mul, show mu * ((z + 1) * Real.exp (2 * mu * u) - (z - 1)) *
              (mu ^ (2 * (N - 1)) *
                (((z + 1) ^ 2 * Real.exp (4 * mu * u)) + (-(z - 1) ^ 2)) ^ (N - 1)) =
              (mu * mu ^ (2 * (N - 1))) * ((z + 1) * Real.exp (2 * mu * u) - (z - 1)) *
                (((z + 1) ^ 2 * Real.exp (4 * mu * u)) + (-(z - 1) ^ 2)) ^ (N - 1) by ring,
            ← pow_succ', show 2 * (N - 1) + 1 = 2 * N - 1 by omega]
        rw [mul_assoc (Real.exp _), hDN, show ∀ x : ℝ,
          Real.exp (-2 * (N : ℝ) * u * (mu + mu)) * x * (z - 1) =
            x * (Real.exp (-2 * (N : ℝ) * u * (mu + mu)) * (z - 1)) from fun _ ↦ by ring, add_pow]
        have hdist : mu ^ (2 * N - 1) * ((z + 1) * Real.exp (2 * mu * u) - (z - 1)) *
              (∑ j ∈ Finset.range (N - 1 + 1),
                ((z + 1) ^ 2 * Real.exp (4 * mu * u)) ^ j * (-(z - 1) ^ 2) ^ (N - 1 - j) *
                  ((N - 1).choose j : ℝ)) *
              (Real.exp (-2 * (N : ℝ) * u * (mu + mu)) * (z - 1)) =
            mu ^ (2 * N - 1) * ∑ j ∈ Finset.range (N - 1 + 1),
              Real.exp (-2 * (N : ℝ) * u * (mu + mu)) *
                ((z + 1) * Real.exp (2 * mu * u) - (z - 1)) * (z - 1) *
                (((z + 1) ^ 2 * Real.exp (4 * mu * u)) ^ j *
                  (-(z - 1) ^ 2) ^ (N - 1 - j) * ((N - 1).choose j : ℝ)) := by
          have h1 : ∀ x : ℝ, mu ^ (2 * N - 1) * ((z + 1) * Real.exp (2 * mu * u) - (z - 1)) * x *
              (Real.exp (-2 * (N : ℝ) * u * (mu + mu)) * (z - 1)) =
              mu ^ (2 * N - 1) * ((Real.exp (-2 * (N : ℝ) * u * (mu + mu)) *
                ((z + 1) * Real.exp (2 * mu * u) - (z - 1)) * (z - 1)) * x) := fun _ ↦ by ring
          rw [h1]; congr 1
          exact Finset.mul_sum _ _ (Real.exp (-2 * (N : ℝ) * u * (mu + mu)) *
            ((z + 1) * Real.exp (2 * mu * u) - (z - 1)) * (z - 1))
        rw [hdist, Nat.sub_add_cancel hN1]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjN : j < N := Finset.mem_range.mp hj
        have hz_pow1 : (z - 1) * (z - 1) ^ (2 * N - 2 - 2 * j) = (z - 1) ^ (2 * N - 1 - 2 * j) := by
          rw [← pow_succ', show 2 * N - 2 - 2 * j + 1 = 2 * N - 1 - 2 * j by omega]
        have hz_pow2 : (z - 1) * (z - 1) ^ (2 * N - 1 - 2 * j) = (z - 1) ^ (2 * N - 2 * j) := by
          rw [← pow_succ', show 2 * N - 1 - 2 * j + 1 = 2 * N - 2 * j by omega]
        have hexpA : Real.exp (-2 * (N : ℝ) * u * (mu + mu)) * Real.exp (2 * mu * u) *
            Real.exp (4 * mu * u) ^ j = Real.exp (-cA j * u) := by
          rw [← Real.exp_nat_mul]; simp only [← Real.exp_add]; congr 1; dsimp [cA]; ring
        have hexpB : Real.exp (-2 * (N : ℝ) * u * (mu + mu)) * Real.exp (4 * mu * u) ^ j =
            Real.exp (-cB j * u) := by
          rw [← Real.exp_nat_mul]; simp only [← Real.exp_add]; congr 1; dsimp [cB]; ring
        rw [mul_pow, ← pow_mul, show (-(z - 1) ^ 2) ^ (N - 1 - j) =
          (-1 : ℝ) ^ (N - 1 - j) * (z - 1) ^ (2 * N - 2 - 2 * j) by
          rw [neg_pow, ← pow_mul, show 2 * (N - 1 - j) = 2 * N - 2 - 2 * j by omega]]
        calc Real.exp (-2 * (N : ℝ) * u * (mu + mu)) *
              ((z + 1) * Real.exp (2 * mu * u) - (z - 1)) * (z - 1) *
              (((z + 1) ^ (2 * j) * Real.exp (4 * mu * u) ^ j) *
                ((-1 : ℝ) ^ (N - 1 - j) * (z - 1) ^ (2 * N - 2 - 2 * j)) * ((N - 1).choose j : ℝ))
            = ((N - 1).choose j : ℝ) * (-1 : ℝ) ^ (N - 1 - j) *
                ((z + 1) * (z + 1) ^ (2 * j) * ((z - 1) * (z - 1) ^ (2 * N - 2 - 2 * j)) *
                    (Real.exp (-2 * (N : ℝ) * u * (mu + mu)) * Real.exp (2 * mu * u) *
                      Real.exp (4 * mu * u) ^ j) -
                  (z + 1) ^ (2 * j) * ((z - 1) * ((z - 1) * (z - 1) ^ (2 * N - 2 - 2 * j))) *
                    (Real.exp (-2 * (N : ℝ) * u * (mu + mu)) *
                      Real.exp (4 * mu * u) ^ j)) := by ring
          _ = _ := by rw [hz_pow1, hz_pow2, hexpA, hexpB]; ring
      set J := ∫ y in (0 : ℝ)..t,
        marginalProb N mu mu 0 y * Real.exp (2 * (N : ℝ) * y * (mu + mu)) *
          ((z * mu + mu) * Real.exp ((t - y) * (mu + mu)) - mu * (z - 1)) ^ N *
          ((z * mu + mu) * Real.exp ((t - y) * (mu + mu)) + mu * (z - 1)) ^ (N - 1)
      have hscale : J * (z - 1) / Real.exp (2 * (N : ℝ) * t * (mu + mu)) =
          mu ^ (2 * N - 1) * ∑ j ∈ Finset.range N, ((N - 1).choose j : ℝ) * (-1 : ℝ) ^ (N - 1 - j) *
            (((z + 1) * ((z + 1) ^ (2 * j) * (z - 1) ^ (2 * N - 1 - 2 * j))) * (-2 * S (cA j)) -
              ((z + 1) ^ (2 * j) * (z - 1) ^ (2 * N - 2 * j)) * (-2 * S (cB j))) := by
        have hpull : J * (z - 1) / Real.exp (2 * (N : ℝ) * t * (mu + mu)) =
            ∫ y in (0 : ℝ)..t, marginalProb N mu mu 0 y *
              (Real.exp (-2 * (N : ℝ) * (t - y) * (mu + mu)) *
                ((z * mu + mu) * Real.exp ((t - y) * (mu + mu)) - mu * (z - 1)) ^ N *
                ((z * mu + mu) * Real.exp ((t - y) * (mu + mu)) + mu * (z - 1)) ^ (N - 1) *
                (z - 1)) := by
          dsimp [J]; rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm _ (Real.exp _), ← mul_assoc,
            ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
          refine intervalIntegral.integral_congr fun y _ ↦ ?_
          have hexp : Real.exp (-(2 * (N : ℝ) * t * (mu + mu))) *
              Real.exp (2 * (N : ℝ) * y * (mu + mu)) =
              Real.exp (-2 * (N : ℝ) * (t - y) * (mu + mu)) := by
            rw [← Real.exp_add]; congr 1; ring
          linear_combination marginalProb N mu mu 0 y *
            ((z * mu + mu) * Real.exp ((t - y) * (mu + mu)) - mu * (z - 1)) ^ N *
            ((z * mu + mu) * Real.exp ((t - y) * (mu + mu)) + mu * (z - 1)) ^ (N - 1) *
            (z - 1) * hexp
        have hcongr2 : (∫ y in (0 : ℝ)..t, marginalProb N mu mu 0 y *
              (Real.exp (-2 * (N : ℝ) * (t - y) * (mu + mu)) *
                ((z * mu + mu) * Real.exp ((t - y) * (mu + mu)) - mu * (z - 1)) ^ N *
                ((z * mu + mu) * Real.exp ((t - y) * (mu + mu)) + mu * (z - 1)) ^ (N - 1) *
                (z - 1))) =
            mu ^ (2 * N - 1) * ∫ y in (0 : ℝ)..t, ∑ j ∈ Finset.range N,
              ((N - 1).choose j : ℝ) * (-1 : ℝ) ^ (N - 1 - j) *
                (((z + 1) * ((z + 1) ^ (2 * j) * (z - 1) ^ (2 * N - 1 - 2 * j))) *
                    (marginalProb N mu mu 0 y * Real.exp (-cA j * (t - y))) -
                  ((z + 1) ^ (2 * j) * (z - 1) ^ (2 * N - 2 * j)) *
                    (marginalProb N mu mu 0 y * Real.exp (-cB j * (t - y)))) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun y _ ↦ ?_
          rw [hint_ker y, ← mul_assoc, mul_comm (marginalProb N mu mu 0 y), mul_assoc,
            Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hcont0 := continuous_marginalProb N mu mu 0
        rw [hpull, hcongr2, intervalIntegral.integral_finsetSum fun j _ ↦
          (by fun_prop : Continuous fun y ↦ ((N - 1).choose j : ℝ) * (-1 : ℝ) ^ (N - 1 - j) *
            (((z + 1) * ((z + 1) ^ (2 * j) * (z - 1) ^ (2 * N - 1 - 2 * j))) *
                (marginalProb N mu mu 0 y * Real.exp (-cA j * (t - y))) -
              ((z + 1) ^ (2 * j) * (z - 1) ^ (2 * N - 2 * j)) *
                (marginalProb N mu mu 0 y * Real.exp (-cB j * (t - y))))).intervalIntegrable 0 t]
        congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun y ↦
            ((z + 1) * ((z + 1) ^ (2 * j) * (z - 1) ^ (2 * N - 1 - 2 * j))) *
              (marginalProb N mu mu 0 y * Real.exp (-cA j * (t - y)))).intervalIntegrable 0 t)
          ((by fun_prop : Continuous fun y ↦ ((z + 1) ^ (2 * j) * (z - 1) ^ (2 * N - 2 * j)) *
            (marginalProb N mu mu 0 y * Real.exp (-cB j * (t - y)))).intervalIntegrable 0 t),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          hS_int (cA j) (hcA_ne j hj), hS_int (cB j) (hcB_ne j hj)]
      have hpref : (mu * (N : ℝ) * (mu + mu) / (mu + mu) ^ (2 * N)) * mu ^ (2 * N - 1) * (-2) =
          -(mu * (N : ℝ) / (2 : ℝ) ^ (2 * N - 2)) := by
        have h2N : (mu + mu) ^ (2 * N) = (2 : ℝ) ^ (2 * N - 2) * 4 * (mu * mu ^ (2 * N - 1)) := by
          have h2 : (2 : ℝ) ^ (2 * N) = (2 : ℝ) ^ (2 * N - 2) * 4 := by
            conv_lhs => rw [show 2 * N = (2 * N - 2) + 2 by omega, pow_add]; norm_num
          have hm : mu ^ (2 * N) = mu * mu ^ (2 * N - 1) := by
            conv_lhs => rw [show 2 * N = (2 * N - 1) + 1 by omega, pow_succ']
          rw [show mu + mu = 2 * mu by ring, mul_pow, h2, hm]
        rw [h2N, show mu + mu = 2 * mu by ring]
        field_simp [hmu.ne', pow_ne_zero (2 * N - 1) hmu.ne',
          (by positivity : (2 : ℝ) ^ (2 * N - 2) ≠ 0)]; norm_num
      rw [show -(mu * (N : ℝ) * (1 - z) * (mu + mu) * J) /
          ((mu + mu) ^ (2 * N) * Real.exp (2 * (N : ℝ) * t * (mu + mu))) =
        (mu * (N : ℝ) * (mu + mu) / (mu + mu) ^ (2 * N)) *
          (J * (z - 1) / Real.exp (2 * (N : ℝ) * t * (mu + mu))) by
        rw [div_mul_div_comm]; congr 1; ring, hscale]; dsimp [PA, PB]
      rw [eval_mul, eval_C, sum_eval_eq, eval_mul, eval_C, sum_eval_eq]
      have hrhs_comb : mu * (N : ℝ) / (2 : ℝ) ^ (2 * N - 2) *
            (∑ x ∈ Finset.range N, (C (((N - 1).choose x : ℝ) * (-1 : ℝ) ^ (N - 1 - x) * S (cA x)) *
              -((X + 1) * ((X + 1) ^ (2 * x) * (X - 1) ^ (2 * N - 1 - 2 * x)))).eval z) +
          mu * (N : ℝ) / (2 : ℝ) ^ (2 * N - 2) *
            (∑ x ∈ Finset.range N, (C (((N - 1).choose x : ℝ) * (-1 : ℝ) ^ (N - 1 - x) * S (cB x)) *
              ((X + 1) ^ (2 * x) * (X - 1) ^ (2 * N - 2 * x))).eval z) =
          -(mu * (N : ℝ) / (2 : ℝ) ^ (2 * N - 2)) *
            ∑ j ∈ Finset.range N, ((N - 1).choose j : ℝ) * (-1 : ℝ) ^ (N - 1 - j) *
              ((z + 1) * ((z + 1) ^ (2 * j) * (z - 1) ^ (2 * N - 1 - 2 * j)) * S (cA j) -
                (z + 1) ^ (2 * j) * (z - 1) ^ (2 * N - 2 * j) * S (cB j)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [eval_mul, eval_C, eval_neg, eval_add, eval_sub, eval_pow, eval_X, eval_one]; ring
      rw [hrhs_comb, ← mul_assoc, ← hpref, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hchar := probGenFun_char_identity N mu mu z t
    have hden_ne : (mu + mu) ^ (2 * N) * Real.exp (2 * (N : ℝ) * t * (mu + mu)) ≠ 0 := by positivity
    have hz_eq : z ^ N * probGenFun N mu mu z t = P₀.eval z + (PA.eval z + PB.eval z) := by
      rw [← hInt_z, hP₀_z]; apply mul_left_cancel₀ hden_ne
      calc (mu + mu) ^ (2 * N) * Real.exp (2 * (N : ℝ) * t * (mu + mu)) *
            (z ^ N * probGenFun N mu mu z t)
          = (mu + mu) ^ (2 * N) * Real.exp (2 * (N : ℝ) * t * (mu + mu)) * z ^ N *
              probGenFun N mu mu z t := by ring
        _ = _ := by rw [hchar]; field_simp [hden_ne]; ring
    rw [eval_add, eval_add, hPlhs_z, hz_eq]; ring
  have hcoeff := congr_arg (fun p : Polynomial ℝ ↦ p.coeff (N + r.val)) hpoly_eq
  have hlhs_c : Plhs.coeff (N + r.val) = marginalProb N mu mu r t := by
    dsimp [Plhs]; rw [sum_coeff_eq, Finset.sum_eq_single r]
    · simp [coeff_C_mul, coeff_X_pow]
    · intro k _ hkr
      simp only [coeff_C_mul, coeff_X_pow, Nat.add_left_cancel_iff, mul_ite, mul_one, mul_zero,
        ite_eq_right_iff]
      exact fun h ↦ absurd (Fin.ext h).symm hkr
    · intro h; exact absurd (Finset.mem_univ r) h
  have hP₀_c : P₀.coeff (N + r.val) = (1 / (4 : ℝ) ^ N) * ((2 * N).choose (N + r.val) : ℝ) *
      ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * (-Real.exp (-4 * mu * t)) ^ l *
        ordinaryHypergeometric (-2 * (l : ℝ)) (-(N : ℝ) + (r.val : ℝ))
          (-2 * (N : ℝ)) (2 : ℝ) := by
    dsimp [P₀]; rw [coeff_C_mul, sum_coeff_eq]; conv_rhs => rw [mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlN : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [coeff_C_mul,
      coeff_X_add_one_pow_mul_X_sub_one_pow (by omega) (by omega) (by omega : 2 * l ≤ 2 * N),
      show -(((2 * l : ℕ) : ℝ)) = -2 * (l : ℝ) by push_cast; ring,
      show -(((2 * N - (N + r.val) : ℕ) : ℝ)) = -(N : ℝ) + (r.val : ℝ) by
        rw [show 2 * N - (N + r.val) = N - r.val by omega, Nat.cast_sub hrN]; ring,
      show -(((2 * N : ℕ) : ℝ)) = -2 * (N : ℝ) by push_cast; ring]; ring
  have hPA_c : PA.coeff (N + r.val) =
      (mu * (N : ℝ) / (2 : ℝ) ^ (2 * N - 2)) * (-1 : ℝ) ^ (N - r.val) *
        ∑ j ∈ Finset.range N, ((N - 1).choose j : ℝ) * (-1 : ℝ) ^ (N - 1 - j) *
          (((2 * N - 1).choose (N + r.val) : ℝ) *
              ordinaryHypergeometric (-2 * (j : ℝ)) (-(N : ℝ) + (r.val : ℝ) + 1)
                (-2 * (N : ℝ) + 1) (2 : ℝ) -
            ((2 * N - 1).choose (N + r.val - 1) : ℝ) *
              ordinaryHypergeometric (-2 * (j : ℝ)) (-(N : ℝ) + (r.val : ℝ))
                (-2 * (N : ℝ) + 1) (2 : ℝ)) * S (cA j) := by
    dsimp [PA]; rw [coeff_C_mul, sum_coeff_eq]; conv_rhs => rw [mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [coeff_C_mul, coeff_odd_rev hr hrN (Finset.mem_range.mp hj)]; ring
  have hPB_c : PB.coeff (N + r.val) =
      (mu * (N : ℝ) / (2 : ℝ) ^ (2 * N - 2)) * (-1 : ℝ) ^ (N - r.val) *
        ((2 * N).choose (N + r.val) : ℝ) *
        ∑ j ∈ Finset.range N, ((N - 1).choose j : ℝ) * (-1 : ℝ) ^ (N - 1 - j) *
          ordinaryHypergeometric (-2 * (j : ℝ)) (-(N : ℝ) + (r.val : ℝ))
            (-2 * (N : ℝ)) (2 : ℝ) * S (cB j) := by
    dsimp [PB]; rw [coeff_C_mul, sum_coeff_eq]
    conv_rhs => rw [mul_assoc _ ((-1 : ℝ) ^ (N - r.val)), mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [coeff_C_mul, coeff_even_rev hr hrN (Finset.mem_range.mp hj)]; ring
  rw [coeff_add, coeff_add, hlhs_c, hP₀_c, hPA_c, hPB_c] at hcoeff
  rw [hcoeff]; dsimp only [S, cA, cB]
  congr 2 <;> [congr 1; skip] <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · rw [show -(2 * mu * (2 * (N : ℝ) - 1 - 2 * (j : ℝ))) * t =
      -2 * mu * t * (2 * (N : ℝ) - 1 - 2 * (j : ℝ)) by ring]
  · rw [show -(4 * mu * ((N : ℝ) - (j : ℝ))) * t =
      -4 * mu * t * ((N : ℝ) - (j : ℝ)) by ring]

private lemma polyPRoots_one_one {mu : ℝ} (hmu : 0 < mu) : polyPRoots 1 mu 1 = -3 * mu := by
  have hroot : (polyP 1 mu).IsRoot (-3 * mu) := by
    rw [IsRoot, eval_polyP, ← eval_polyQ, ← eval_polyQEven, eval_polyQ, eval_polyQEven]
    simp only [Finset.range_one, Finset.prod_singleton, Nat.cast_zero, mul_zero, zero_add,
      mul_one]; ring
  obtain ⟨k, hk⟩ := (isRoot_polyP_iff hmu (-3 * mu)).mp hroot
  fin_cases k
  · exfalso; dsimp at hk; rw [polyPRoots_zero hmu] at hk; linarith
  · exact hk.symm

private lemma polyPResidueRatio_one {mu : ℝ} (hmu : 0 < mu) :
    polyPResidueRatio 1 mu 0 = 1 / 3 ∧ polyPResidueRatio 1 mu 1 = 1 / 6 := by
  have h0 := two_mul_polyPResidueRatio_zero (N := 1) hmu
  rw [symmEmptyStatProb_def] at h0; norm_num [Nat.choose] at h0
  have hden1 : polyPResidueDenom 1 mu 1 = -6 * mu := by
    rw [polyPResidueDenom_eq_two_mul_prod hmu 1,
      show (Finset.univ.erase (1 : Fin 2)) = {0} by decide, Finset.prod_singleton,
      polyPRoots_one_one hmu, polyPRoots_zero hmu]; ring
  refine ⟨by linarith, ?_⟩
  rw [polyPResidueRatio_def, polyPRoots_one_one hmu, hden1, eval_polyQ]
  simp only [Finset.range_one, Finset.prod_singleton, Nat.cast_zero, mul_zero, zero_add, mul_one]
  field_simp [hmu.ne']; ring

/-- Explicit specialization at $N = 1$: for $\lambda = \mu > 0$ and $t \ge 0$,
$p(0, t) = \frac{2}{3} + \frac{1}{3} e^{-3 \mu t}$. -/
theorem marginalProb_zero_one_eq_of_eq {mu : ℝ} (hmu : 0 < mu) {t : ℝ} (ht : 0 ≤ t) :
    marginalProb 1 mu mu 0 t = 2 / 3 + (1 / 3) * Real.exp (-3 * mu * t) := by
  rw [marginalProb_zero_eq_sum_polyPResidueRatio hmu ht, Fin.sum_univ_two,
    (polyPResidueRatio_one hmu).1, (polyPResidueRatio_one hmu).2, polyPRoots_zero hmu,
    polyPRoots_one_one hmu, zero_mul, Real.exp_zero]; ring

/-- Explicit specialization at $N = 1, r = 1$ directly evaluating `marginalProb_pos_eq_of_eq`:
for $\lambda = \mu > 0$ and $t \ge 0$, $p(1, t) = \frac{1}{3} (1 - e^{-3 \mu t})$. -/
theorem marginalProb_one_one_eq_of_eq {mu : ℝ} (hmu : 0 < mu) {t : ℝ} (ht : 0 ≤ t) :
    marginalProb 1 mu mu 1 t = (1 / 3) * (1 - Real.exp (-3 * mu * t)) := by
  rw [marginalProb_pos_eq_of_eq hmu 1 le_rfl ht]
  have hg0 : ∀ b c : ℝ, ordinaryHypergeometric 0 b c (2 : ℝ) = 1 := fun b c ↦ by
    simpa [ascPochhammer_zero] using
      Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_choose 0 b c (2 : ℝ)
  have hg2 : ordinaryHypergeometric (-2 : ℝ) 0 (-2 : ℝ) (2 : ℝ) = 1 := by
    simpa [Finset.sum_range_succ, ascPochhammer_succ_eval] using
      Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_choose 2 (0 : ℝ) (-2 : ℝ) (2 : ℝ)
  have habs1 : |(-3 * mu)| = 3 * mu := by rw [abs_of_neg (by linarith)]; ring
  simp only [Fin.val_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Fin.sum_univ_succ, Fin.succ_zero_eq_one, (polyPResidueRatio_one hmu).1,
    (polyPResidueRatio_one hmu).2, polyPRoots_zero hmu, polyPRoots_one_one hmu, abs_zero, habs1]
  norm_num [Nat.choose, hg0, hg2]
  field_simp [hmu.ne']; ring

end InteriorStateTransient

end Papers.arxiv_2201_03977
