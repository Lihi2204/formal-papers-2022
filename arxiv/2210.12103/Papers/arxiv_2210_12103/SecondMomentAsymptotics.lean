module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Delcourt, Reaz Huq, Pawel Pralat,
   "Almost All 9-Regular Graphs Have a Modulo-5 Orientation", arXiv:2210.12103,
   https://arxiv.org/abs/2210.12103, DOI: https://doi.org/10.37236/12513. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12103.SecondMomentHessian

import PaperLib.Analysis.Asymptotics.MultivariateGaussianSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Second-Moment Asymptotics via Stirling Approximation and Discrete Laplace's Method

This module completes the asymptotic evaluation of the second moment $\mathbb{E}[Y(2m)^2]$ and
proves that the second-moment ratio converges to $9/7$ (Section 3, Equations `(6)`–`(9)` of
Delcourt–Huq–Prałat, `arXiv:2210.12103`):

1. **Uniform Stirling bounds and exact factorization (`stirlingLeading`, `secondMomentTerm`)**:
   factoring every summand over $\mathbf{k} \in I(2m)$ into a uniformly bounded Stirling correction
   ratio `stirlingRatio m k`, a polynomial prefactor `sqrtPrefactor m k`, and the exponential
   rate $\exp(2m f(\mathbf{k}/(2m)))$.
2. **Local Gaussian window $J_0 = \{\mathbf{z} : \|\mathbf{z} - \hat{\mathbf{z}}\|_\infty \le
   (2m)^{-2/5}\}$ and exponential tail decay**:
   establishing uniform local approximation via `abs_exponentF_sub_quad_le` and exponential tail
   suppression outside $J_0$ via `exists_pos_exponentF_le_sub_sq`.
3. **Second-moment asymptotic (`tendsto_integral_sq_validOrientationCount_div`) and ratio limit
   (`tendsto_second_moment_ratio`)**:
   applying `Asymptotics.tendsto_discrete_laplace_sum_comp` along $\varphi(m) = 2m$ to deduce
   $$\frac{\mathbb{E}[Y(2m)^2]}{(81/8)^{2m}} \xrightarrow[m \to \infty]{} \frac{81}{7},
     \qquad
     \frac{\mathbb{E}[Y(2m)^2]}{\mathbb{E}[Y(2m)]^2} \xrightarrow[m \to \infty]{} \frac{9}{7}.$$

## Main declarations

* `Papers.arxiv_2210_12103.secondMomentTerm`.
* `Papers.arxiv_2210_12103.tendsto_integral_sq_validOrientationCount_div`.
* `Papers.arxiv_2210_12103.tendsto_second_moment_ratio`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.12103`, Section 3,
Equations `(6)`–`(9)`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators Matrix Nat Asymptotics

namespace Papers.arxiv_2210_12103

/-! ### 1. Uniform Stirling Bounds and Exact Summand Factorization -/

/-- Stirling leading term for `s!`, defined as `1` at `s = 0` and
`√(2 π s) * (s / e)^s` for `s ≥ 1`. -/
private noncomputable def stirlingLeading (s : ℕ) : ℝ :=
  if s = 0 then 1 else Real.sqrt (2 * Real.pi * s) * ((s : ℝ) / Real.exp 1) ^ s

private lemma stirlingLeading_pos (s : ℕ) : 0 < stirlingLeading s := by
  dsimp only [stirlingLeading]
  split_ifs with hs
  · exact zero_lt_one
  · have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity

private lemma one_le_factorial_div_stirlingLeading (s : ℕ) :
    1 ≤ (s ! : ℝ) / stirlingLeading s := by
  rw [one_le_div (stirlingLeading_pos s)]
  dsimp only [stirlingLeading]
  split_ifs with hs
  · subst hs; simp
  · exact Stirling.le_factorial_stirling s

private lemma tendsto_factorial_div_stirlingLeading :
    Tendsto (fun s : ℕ ↦ (s ! : ℝ) / stirlingLeading s) atTop (𝓝 1) := by
  have hst := Stirling.factorial_isEquivalent_stirling
  have hst_nat : (fun s : ℕ ↦ (s ! : ℝ)) ~[atTop]
      (fun s : ℕ ↦ Real.sqrt (2 * Real.pi * s) * ((s : ℝ) / Real.exp 1) ^ s) := by
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      hst.comp_tendsto tendsto_natCast_atTop_atTop
  have hlim := (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp hst_nat
  · refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with s hs
    have hs_ne : s ≠ 0 := by omega
    simp [stirlingLeading, hs_ne]
  · filter_upwards [eventually_ge_atTop 1] with s hs
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity

private lemma exists_stirling_upper :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℕ, (s ! : ℝ) / stirlingLeading s ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_factorial_div_stirlingLeading.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  let B : ℝ := Finset.sum (Finset.range N) fun s ↦ (s ! : ℝ) / stirlingLeading s
  have hB_nn : 0 ≤ B :=
    Finset.sum_nonneg fun s _ ↦ div_nonneg (Nat.cast_nonneg _) (stirlingLeading_pos s).le
  refine ⟨max 2 B, le_trans (by norm_num) (le_max_left _ _), fun s ↦ ?_⟩
  by_cases hs : N ≤ s
  · exact (hN s hs).trans (le_max_left _ _)
  · push Not at hs
    have hle_sum : (s ! : ℝ) / stirlingLeading s ≤ B :=
      Finset.single_le_sum
        (fun i _ ↦ div_nonneg (Nat.cast_nonneg _) (stirlingLeading_pos i).le)
        (Finset.mem_range.mpr hs)
    exact hle_sum.trans (le_max_right _ _)

private lemma stirlingLeading_eq_sqrt_mul_exp (s : ℕ) :
    stirlingLeading s =
      (if s = 0 then 1 else Real.sqrt (2 * Real.pi * s)) *
        Real.exp ((s : ℝ) * Real.log s - s) := by
  dsimp only [stirlingLeading]
  split_ifs with hs
  · subst hs; simp
  · have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    congr 1
    rw [← Real.exp_log (div_pos hs_pos (Real.exp_pos 1)), ← Real.exp_nat_mul]
    congr 1
    rw [Real.log_div hs_pos.ne' (Real.exp_ne_zero 1), Real.log_exp]
    ring

private lemma natCast_mul_log_eq_entH_add {n : ℝ} (hn : 0 < n) (s : ℕ) :
    (s : ℝ) * Real.log s = n * entH ((s : ℝ) / n) + (s : ℝ) * Real.log n := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [entH_def]; simp
  · have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    rw [entH_eq_mul_log, Real.log_div hs_pos.ne' hn.ne']
    field_simp [hn.ne']
    ring

private lemma prod_univ_twelve_real (f : Fin 12 → ℝ) :
    ∏ i : Fin 12, f i =
      f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 * f 10 * f 11 := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, mul_assoc]
  rfl

private lemma sum_univ_twelve_real (f : Fin 12 → ℝ) :
    ∑ i : Fin 12, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

private lemma groupCounts_cast_eq_two_mul_groupWeights {m : ℕ} (hm : 1 ≤ m) {k : Fin 9 → ℕ}
    (hk : IsFeasibleConfig m k) (j : Fin 12) :
    (groupCounts m k j : ℝ) = ((2 * m : ℕ) : ℝ) * groupWeights (scaledConfig m k) j := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rcases hk with ⟨h0, h12, h78, h34, h56⟩
  have hsub1 : (k 0 - k 1 - k 2 : ℕ) = (k 0 : ℝ) - (k 1 : ℝ) - (k 2 : ℝ) := by
    have : (k 0 - k 1 - k 2 : ℕ) + k 1 + k 2 = k 0 := by omega
    have hR : ((k 0 - k 1 - k 2 : ℕ) : ℝ) + k 1 + k 2 = k 0 := by exact_mod_cast this
    linarith
  have hsub2 : (k 0 - k 7 - k 8 : ℕ) = (k 0 : ℝ) - (k 7 : ℝ) - (k 8 : ℝ) := by
    have : (k 0 - k 7 - k 8 : ℕ) + k 7 + k 8 = k 0 := by omega
    have hR : ((k 0 - k 7 - k 8 : ℕ) : ℝ) + k 7 + k 8 = k 0 := by exact_mod_cast this
    linarith
  have hsub3 : (m - k 0 - k 3 - k 4 : ℕ) = (m : ℝ) - (k 0 : ℝ) - (k 3 : ℝ) - (k 4 : ℝ) := by
    have : (m - k 0 - k 3 - k 4 : ℕ) + k 0 + k 3 + k 4 = m := by omega
    have hR : ((m - k 0 - k 3 - k 4 : ℕ) : ℝ) + k 0 + k 3 + k 4 = m := by exact_mod_cast this
    linarith
  have hsub4 : (m - k 0 - k 5 - k 6 : ℕ) = (m : ℝ) - (k 0 : ℝ) - (k 5 : ℝ) - (k 6 : ℝ) := by
    have : (m - k 0 - k 5 - k 6 : ℕ) + k 0 + k 5 + k 6 = m := by omega
    have hR : ((m - k 0 - k 5 - k 6 : ℕ) : ℝ) + k 0 + k 5 + k 6 = m := by exact_mod_cast this
    linarith
  fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
       groupCounts_apply, groupWeights_apply, scaledConfig_def]
     try rw [hsub1]
     try rw [hsub2]
     try rw [hsub3]
     try rw [hsub4]
     push_cast
     field_simp [hm_pos.ne'])

private lemma inInCount_cast_eq_two_mul_bLinear {m : ℕ} (hm : 1 ≤ m) {k : Fin 9 → ℕ}
    (hk : IsFeasibleConfig m k) :
    (inInCount m k : ℝ) = ((2 * m : ℕ) : ℝ) * bLinear (scaledConfig m k) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hZ : ((inInCount m k : ℕ) : ℝ) = ((inInCount m k : ℤ) : ℝ) := by norm_cast
  rw [hZ, inInCount_cast_int hk]
  push_cast
  simp only [bLinear_def, scaledConfig_def]
  field_simp [hm_pos.ne']
  ring

private lemma inOutCount_cast_eq_two_mul_sub_bLinear {m : ℕ} (hm : 1 ≤ m) {k : Fin 9 → ℕ}
    (hk : IsFeasibleConfig m k) :
    (inOutCount m k : ℝ) = ((2 * m : ℕ) : ℝ) * (9 / 2 - bLinear (scaledConfig m k)) := by
  have hsum := inInCount_add_inOutCount hk
  have hsumR : (inInCount m k : ℝ) + (inOutCount m k : ℝ) = 9 * (m : ℝ) := by exact_mod_cast hsum
  rw [inInCount_cast_eq_two_mul_bLinear hm hk] at hsumR
  push_cast at hsumR ⊢
  linarith

/-- Exact summand in $\mathbb{E}[Y(2m)^2]$ indexed by $\mathbf{k} \in I(2m)$. -/
noncomputable def secondMomentTerm (m : ℕ) (k : Fin 9 → ℕ) : ℝ :=
  ((groupMultinomial m k : ℝ) * (spointsCount m k : ℝ) *
    ((inInCount m k)! : ℝ) * ((inOutCount m k)! : ℝ)) /
    (#(SimpleGraph.pairingFinset (NineHalfEdge (2 * m))) : ℝ)

/-- Ratio of actual factorials to their Stirling leading terms in `secondMomentTerm m k`. -/
private noncomputable def stirlingRatio (m : ℕ) (k : Fin 9 → ℕ) : ℝ :=
  (((2 * m)! : ℝ) / stirlingLeading (2 * m)) *
  (((inInCount m k)! : ℝ) / stirlingLeading (inInCount m k)) *
  (((inOutCount m k)! : ℝ) / stirlingLeading (inOutCount m k)) *
  (((9 * m)! : ℝ) / stirlingLeading (9 * m)) /
  ((∏ j : Fin 12, (((groupCounts m k j)! : ℝ) / stirlingLeading (groupCounts m k j))) *
    (((18 * m)! : ℝ) / stirlingLeading (18 * m)))

/-- Polynomial $\sqrt{2\pi s}$ prefactor in `secondMomentTerm m k`. -/
private noncomputable def sqrtPrefactor (m : ℕ) (k : Fin 9 → ℕ) : ℝ :=
  (if inInCount m k = 0 then 1 else Real.sqrt (2 * Real.pi * inInCount m k)) *
  (if inOutCount m k = 0 then 1 else Real.sqrt (2 * Real.pi * inOutCount m k)) *
  Real.sqrt (2 * Real.pi * (2 * m : ℕ)) *
  Real.sqrt (2 * Real.pi * (9 * m : ℕ)) /
  ((∏ j : Fin 12,
      if groupCounts m k j = 0 then 1 else Real.sqrt (2 * Real.pi * groupCounts m k j)) *
    Real.sqrt (2 * Real.pi * (18 * m : ℕ)))

private lemma secondMomentTerm_eq_factorial_ratio {m : ℕ} {k : Fin 9 → ℕ}
    (hk : IsFeasibleConfig m k) :
    secondMomentTerm m k =
      (((2 * m)! : ℝ) * (spointsCount m k : ℝ) * ((inInCount m k)! : ℝ) *
        ((inOutCount m k)! : ℝ) * ((9 * m)! : ℝ) * (2 : ℝ) ^ (9 * m)) /
      ((∏ j : Fin 12, ((groupCounts m k j)! : ℝ)) * ((18 * m)! : ℝ)) := by
  have hmult : (groupMultinomial m k : ℝ) * (∏ j : Fin 12, ((groupCounts m k j)! : ℝ)) =
      ((2 * m)! : ℝ) := by
    exact_mod_cast groupMultinomial_mul_prod_factorial hk
  have hpair : (#(SimpleGraph.pairingFinset (NineHalfEdge (2 * m))) : ℝ) *
      ((9 * m)! : ℝ) * (2 : ℝ) ^ (9 * m) = ((18 * m)! : ℝ) := by
    exact_mod_cast card_ninePairingFinset_mul_factorial m
  have hprod_ne : (∏ j : Fin 12, ((groupCounts m k j)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpair_ne : (#(SimpleGraph.pairingFinset (NineHalfEdge (2 * m))) : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_mul] at hpair
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) hpair.symm
  have h9_ne : ((9 * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h18_ne : ((18 * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2_ne : (2 : ℝ) ^ (9 * m) ≠ 0 := by positivity
  dsimp only [secondMomentTerm]
  rw [div_eq_div_iff hpair_ne (mul_ne_zero hprod_ne h18_ne), ← hpair]
  calc
    (groupMultinomial m k : ℝ) * (spointsCount m k : ℝ) * ((inInCount m k)! : ℝ) *
        ((inOutCount m k)! : ℝ) * ((∏ j : Fin 12, ((groupCounts m k j)! : ℝ)) *
          ((#(SimpleGraph.pairingFinset (NineHalfEdge (2 * m))) : ℝ) *
            ((9 * m)! : ℝ) * (2 : ℝ) ^ (9 * m)))
      = ((groupMultinomial m k : ℝ) * (∏ j : Fin 12, ((groupCounts m k j)! : ℝ))) *
          (spointsCount m k : ℝ) * ((inInCount m k)! : ℝ) * ((inOutCount m k)! : ℝ) *
          ((9 * m)! : ℝ) * (2 : ℝ) ^ (9 * m) *
          (#(SimpleGraph.pairingFinset (NineHalfEdge (2 * m))) : ℝ) := by ring
    _ = ((2 * m)! : ℝ) * (spointsCount m k : ℝ) * ((inInCount m k)! : ℝ) *
          ((inOutCount m k)! : ℝ) * ((9 * m)! : ℝ) * (2 : ℝ) ^ (9 * m) *
          (#(SimpleGraph.pairingFinset (NineHalfEdge (2 * m))) : ℝ) := by rw [hmult]

private lemma exp_two_mul_exponentF_eq {m : ℕ} (hm : 1 ≤ m) {k : Fin 9 → ℕ}
    (hk : IsFeasibleConfig m k) :
    Real.exp (((2 * m : ℕ) : ℝ) * exponentF (scaledConfig m k)) =
      (Real.exp (((2 * m : ℕ) : ℝ) * Real.log ((2 * m : ℕ) : ℝ) - ((2 * m : ℕ) : ℝ)) *
        (spointsCount m k : ℝ) *
        Real.exp ((inInCount m k : ℝ) * Real.log (inInCount m k) - inInCount m k) *
        Real.exp ((inOutCount m k : ℝ) * Real.log (inOutCount m k) - inOutCount m k) *
        Real.exp (((9 * m : ℕ) : ℝ) * Real.log ((9 * m : ℕ) : ℝ) - ((9 * m : ℕ) : ℝ)) *
        (2 : ℝ) ^ (9 * m)) /
      ((∏ j : Fin 12,
          Real.exp ((groupCounts m k j : ℝ) * Real.log (groupCounts m k j) - groupCounts m k j)) *
        Real.exp (((18 * m : ℕ) : ℝ) * Real.log ((18 * m : ℕ) : ℝ) - ((18 * m : ℕ) : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by push_cast; positivity
  have hsp_pos : (0 : ℝ) < (spointsCount m k : ℝ) := by
    rw [spointsCount_def]; positivity
  have hrhs_pos : 0 <
      (Real.exp (((2 * m : ℕ) : ℝ) * Real.log ((2 * m : ℕ) : ℝ) - ((2 * m : ℕ) : ℝ)) *
        (spointsCount m k : ℝ) *
        Real.exp ((inInCount m k : ℝ) * Real.log (inInCount m k) - inInCount m k) *
        Real.exp ((inOutCount m k : ℝ) * Real.log (inOutCount m k) - inOutCount m k) *
        Real.exp (((9 * m : ℕ) : ℝ) * Real.log ((9 * m : ℕ) : ℝ) - ((9 * m : ℕ) : ℝ)) *
        (2 : ℝ) ^ (9 * m)) /
      ((∏ j : Fin 12,
          Real.exp ((groupCounts m k j : ℝ) * Real.log (groupCounts m k j) - groupCounts m k j)) *
        Real.exp (((18 * m : ℕ) : ℝ) * Real.log ((18 * m : ℕ) : ℝ) - ((18 * m : ℕ) : ℝ))) := by
    positivity
  apply Real.log_injOn_pos (Real.exp_pos _) hrhs_pos
  rw [Real.log_exp]
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_prod (fun _ _ ↦ (Real.exp_pos _).ne')]
  simp_rw [Real.log_exp]
  rw [Real.log_pow]
  have hgc_cast := groupCounts_cast_eq_two_mul_groupWeights hm hk
  have hin_cast := inInCount_cast_eq_two_mul_bLinear hm hk
  have hout_cast := inOutCount_cast_eq_two_mul_sub_bLinear hm hk
  have hsp_log : Real.log (spointsCount m k : ℝ) =
      ((k 1 + k 3 + k 5 + k 7 : ℕ) : ℝ) * Real.log 36 +
      ((k 2 + k 4 + k 6 + k 8 : ℕ) : ℝ) * Real.log 504 +
      ((groupCounts m k 2 + groupCounts m k 8 + groupCounts m k 11 +
        groupCounts m k 5 : ℕ) : ℝ) * Real.log 756 := by
    rw [spointsCount_def]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    rfl
  rw [natCast_mul_log_eq_entH_add hn_pos (inInCount m k),
    natCast_mul_log_eq_entH_add hn_pos (inOutCount m k)]
  simp_rw [natCast_mul_log_eq_entH_add hn_pos (groupCounts m k _)]
  rw [hsp_log]
  simp only [sum_univ_twelve_real, hgc_cast, hin_cast, hout_cast]
  have hdiv_n : ∀ x : ℝ, (((2 * m : ℕ) : ℝ) * x) / ((2 * m : ℕ) : ℝ) = x :=
    fun x ↦ mul_div_cancel_left₀ x hn_pos.ne'
  simp_rw [hdiv_n]
  have hlog9m : Real.log ((9 * m : ℕ) : ℝ) = Real.log (9 / 2) + Real.log ((2 * m : ℕ) : ℝ) := by
    push_cast
    rw [show 9 * (m : ℝ) = (9 / 2) * (2 * (m : ℝ)) by ring,
      Real.log_mul (by norm_num) (by positivity)]
  have hlog18m : Real.log ((18 * m : ℕ) : ℝ) = Real.log 9 + Real.log ((2 * m : ℕ) : ℝ) := by
    push_cast
    rw [show 18 * (m : ℝ) = 9 * (2 * (m : ℝ)) by ring,
      Real.log_mul (by norm_num) (by positivity)]
  have hlog36 : Real.log 36 = 2 * Real.log 2 + 2 * Real.log 3 := by
    rw [show (36 : ℝ) = 2 ^ 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    norm_num
  have hlog504 : Real.log 504 = 3 * Real.log 2 + 2 * Real.log 3 + Real.log 7 := by
    rw [show (504 : ℝ) = 2 ^ 3 * 3 ^ 2 * 7 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    norm_num
  have hlog756 : Real.log 756 = 2 * Real.log 2 + 3 * Real.log 3 + Real.log 7 := by
    rw [show (756 : ℝ) = 2 ^ 2 * 3 ^ 3 * 7 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    norm_num
  have hlog9_2 : Real.log (9 / 2 : ℝ) = Real.log 9 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog9473 : Real.log (9 * 4 * 7 * 3 : ℝ) = 2 * Real.log 2 + 3 * Real.log 3 + Real.log 7 := by
    have h756 : (9 * 4 * 7 * 3 : ℝ) = 756 := by norm_num
    rw [h756, hlog756]
  rw [hlog9m, hlog18m, hlog36, hlog504, hlog756, hlog9_2]
  simp only [exponentF_def, groupWeights_apply, groupCounts_apply, scaledConfig_def,
    sum_univ_twelve_real]
  rw [hlog9473]
  rcases hk with ⟨h0, h12, h78, h34, h56⟩
  have hsub1 : (k 0 - k 1 - k 2 : ℕ) = (k 0 : ℝ) - (k 1 : ℝ) - (k 2 : ℝ) := by
    have : (k 0 - k 1 - k 2 : ℕ) + k 1 + k 2 = k 0 := by omega
    have hR : ((k 0 - k 1 - k 2 : ℕ) : ℝ) + k 1 + k 2 = k 0 := by exact_mod_cast this
    linarith
  have hsub2 : (k 0 - k 7 - k 8 : ℕ) = (k 0 : ℝ) - (k 7 : ℝ) - (k 8 : ℝ) := by
    have : (k 0 - k 7 - k 8 : ℕ) + k 7 + k 8 = k 0 := by omega
    have hR : ((k 0 - k 7 - k 8 : ℕ) : ℝ) + k 7 + k 8 = k 0 := by exact_mod_cast this
    linarith
  have hsub3 : (m - k 0 - k 3 - k 4 : ℕ) = (m : ℝ) - (k 0 : ℝ) - (k 3 : ℝ) - (k 4 : ℝ) := by
    have : (m - k 0 - k 3 - k 4 : ℕ) + k 0 + k 3 + k 4 = m := by omega
    have hR : ((m - k 0 - k 3 - k 4 : ℕ) : ℝ) + k 0 + k 3 + k 4 = m := by exact_mod_cast this
    linarith
  have hsub4 : (m - k 0 - k 5 - k 6 : ℕ) = (m : ℝ) - (k 0 : ℝ) - (k 5 : ℝ) - (k 6 : ℝ) := by
    have : (m - k 0 - k 5 - k 6 : ℕ) + k 0 + k 5 + k 6 = m := by omega
    have hR : ((m - k 0 - k 5 - k 6 : ℕ) : ℝ) + k 0 + k 5 + k 6 = m := by exact_mod_cast this
    linarith
  push_cast
  rw [hsub1, hsub2, hsub3, hsub4]
  field_simp [hm_pos.ne']
  ring

/-- Exact factorization of `secondMomentTerm m k` into Stirling ratio, $\sqrt{2\pi s}$ prefactor,
and $\exp(2m f(\mathbf{z}))$. -/
private theorem secondMomentTerm_eq_prod {m : ℕ} (hm : 1 ≤ m) {k : Fin 9 → ℕ}
    (hk : IsFeasibleConfig m k) :
    secondMomentTerm m k =
      stirlingRatio m k * sqrtPrefactor m k *
        Real.exp (((2 * m : ℕ) : ℝ) * exponentF (scaledConfig m k)) := by
  rw [secondMomentTerm_eq_factorial_ratio hk, exp_two_mul_exponentF_eq hm hk]
  have h2m_ne : 2 * m ≠ 0 := by omega
  have h9m_ne : 9 * m ≠ 0 := by omega
  have h18m_ne : 18 * m ≠ 0 := by omega
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsl_ne : ∀ s : ℕ, stirlingLeading s ≠ 0 := fun s ↦ (stirlingLeading_pos s).ne'
  have hsq_ne : ∀ s : ℕ, (if s = 0 then (1 : ℝ) else Real.sqrt (2 * Real.pi * s)) ≠ 0 := by
    intro s
    split_ifs with hs
    · exact one_ne_zero
    · have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
      positivity
  have hexp_ne : ∀ x : ℝ, Real.exp x ≠ 0 := Real.exp_ne_zero
  have hsp_ne : (spointsCount m k : ℝ) ≠ 0 := by rw [spointsCount_def]; positivity
  have hpow2_ne : (2 : ℝ) ^ (9 * m) ≠ 0 := by positivity
  have hprod_sl_ne : (∏ j : Fin 12, stirlingLeading (groupCounts m k j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hsl_ne _
  have hprod_sq_ne :
      (∏ j : Fin 12,
        if groupCounts m k j = 0 then (1 : ℝ)
        else Real.sqrt (2 * Real.pi * groupCounts m k j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hsq_ne _
  have hprod_exp_ne :
      (∏ j : Fin 12,
        Real.exp
          ((groupCounts m k j : ℝ) * Real.log (groupCounts m k j) - groupCounts m k j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hexp_ne _
  have hprod_fact_ne : (∏ j : Fin 12, ((groupCounts m k j)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod_sl_eq :
      (∏ j : Fin 12, stirlingLeading (groupCounts m k j)) =
      (∏ j : Fin 12,
        if groupCounts m k j = 0 then 1 else Real.sqrt (2 * Real.pi * groupCounts m k j)) *
      (∏ j : Fin 12,
        Real.exp ((groupCounts m k j : ℝ) * Real.log (groupCounts m k j) - groupCounts m k j)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ stirlingLeading_eq_sqrt_mul_exp (groupCounts m k j)
  dsimp only [stirlingRatio, sqrtPrefactor]
  rw [Finset.prod_div_distrib, hprod_sl_eq,
    stirlingLeading_eq_sqrt_mul_exp (2 * m),
    stirlingLeading_eq_sqrt_mul_exp (inInCount m k),
    stirlingLeading_eq_sqrt_mul_exp (inOutCount m k),
    stirlingLeading_eq_sqrt_mul_exp (9 * m),
    stirlingLeading_eq_sqrt_mul_exp (18 * m)]
  simp only [h2m_ne, h9m_ne, h18m_ne, ↓reduceIte]
  by_cases hin0 : inInCount m k = 0 <;> by_cases hout0 : inOutCount m k = 0 <;>
    simp only [hin0, hout0, ↓reduceIte]
  · field_simp [hsl_ne, hexp_ne, hsp_ne, hpow2_ne, hprod_sq_ne, hprod_exp_ne, hprod_fact_ne,
      hpi_pos.ne', h2m_ne, h9m_ne, h18m_ne]
  · have hout_pos : (0 : ℝ) < inOutCount m k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hout0)
    field_simp [hsl_ne, hexp_ne, hsp_ne, hpow2_ne, hprod_sq_ne, hprod_exp_ne, hprod_fact_ne,
      hpi_pos.ne', h2m_ne, h9m_ne, h18m_ne, hout_pos.ne']
  · have hin_pos : (0 : ℝ) < inInCount m k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hin0)
    field_simp [hsl_ne, hexp_ne, hsp_ne, hpow2_ne, hprod_sq_ne, hprod_exp_ne, hprod_fact_ne,
      hpi_pos.ne', h2m_ne, h9m_ne, h18m_ne, hin_pos.ne']
  · have hin_pos : (0 : ℝ) < inInCount m k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hin0)
    have hout_pos : (0 : ℝ) < inOutCount m k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hout0)
    field_simp [hsl_ne, hexp_ne, hsp_ne, hpow2_ne, hprod_sq_ne, hprod_exp_ne, hprod_fact_ne,
      hpi_pos.ne', h2m_ne, h9m_ne, h18m_ne, hin_pos.ne', hout_pos.ne']

/-! ### 2. Polynomial Bounds and Local Gaussian Approximation on $J_0$ -/

private lemma secondMomentTerm_nonneg (m : ℕ) (k : Fin 9 → ℕ) :
    0 ≤ secondMomentTerm m k := by
  dsimp only [secondMomentTerm]
  positivity

private lemma exists_poly_bound_secondMomentTerm :
    ∃ K_poly : ℝ, 0 < K_poly ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ k ∈ feasibleRegion m,
      secondMomentTerm m k ≤
        K_poly * (((2 * m : ℕ) : ℝ) ^ 2) *
          Real.exp (((2 * m : ℕ) : ℝ) * exponentF (scaledConfig m k)) := by
  obtain ⟨C, hC1, hC_ub⟩ := exists_stirling_upper
  refine ⟨C ^ 4 * 2000, by positivity, fun {m} hm k hk ↦ ?_⟩
  have hk_feas := mem_feasibleRegion.mp hk
  rw [secondMomentTerm_eq_prod hm hk_feas]
  have hsl_nn : ∀ s : ℕ, 0 ≤ ((s ! : ℝ) / stirlingLeading s) :=
    fun s ↦ div_nonneg (Nat.cast_nonneg _) (stirlingLeading_pos s).le
  have one_le_prod12 : ∀ f : Fin 12 → ℝ, (∀ j, 1 ≤ f j) → 1 ≤ ∏ j : Fin 12, f j := by
    intro f hf
    have h0 := hf 0; have h1 := hf 1; have h2 := hf 2; have h3 := hf 3
    have h4 := hf 4; have h5 := hf 5; have h6 := hf 6; have h7 := hf 7
    have h8 := hf 8; have h9 := hf 9; have h10 := hf 10; have h11 := hf 11
    have h01 : 1 ≤ f 0 * f 1 := by nlinarith
    have h23 : 1 ≤ f 2 * f 3 := by nlinarith
    have h45 : 1 ≤ f 4 * f 5 := by nlinarith
    have h67 : 1 ≤ f 6 * f 7 := by nlinarith
    have h89 : 1 ≤ f 8 * f 9 := by nlinarith
    have h1011 : 1 ≤ f 10 * f 11 := by nlinarith
    have h03 : 1 ≤ (f 0 * f 1) * (f 2 * f 3) := by nlinarith
    have h47 : 1 ≤ (f 4 * f 5) * (f 6 * f 7) := by nlinarith
    have h811 : 1 ≤ (f 8 * f 9) * (f 10 * f 11) := by nlinarith
    have h07 : 1 ≤ ((f 0 * f 1) * (f 2 * f 3)) * ((f 4 * f 5) * (f 6 * f 7)) := by nlinarith
    have h011 : 1 ≤ (((f 0 * f 1) * (f 2 * f 3)) * ((f 4 * f 5) * (f 6 * f 7))) *
        ((f 8 * f 9) * (f 10 * f 11)) := by nlinarith
    rw [prod_univ_twelve_real]
    linarith [show f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 * f 10 * f 11 =
      (((f 0 * f 1) * (f 2 * f 3)) * ((f 4 * f 5) * (f 6 * f 7))) *
        ((f 8 * f 9) * (f 10 * f 11)) by ring]
  have hst_nn : 0 ≤ stirlingRatio m k := by
    dsimp only [stirlingRatio]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (hsl_nn _) (hsl_nn _)) (hsl_nn _)) (hsl_nn _))
      (mul_nonneg (Finset.prod_nonneg fun j _ ↦ hsl_nn _) (hsl_nn _))
  have hst_le : stirlingRatio m k ≤ C ^ 4 := by
    dsimp only [stirlingRatio]
    have hnum_nn :
        0 ≤ (((2 * m)! : ℝ) / stirlingLeading (2 * m)) *
          (((inInCount m k)! : ℝ) / stirlingLeading (inInCount m k)) *
          (((inOutCount m k)! : ℝ) / stirlingLeading (inOutCount m k)) *
          (((9 * m)! : ℝ) / stirlingLeading (9 * m)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (hsl_nn _) (hsl_nn _)) (hsl_nn _)) (hsl_nn _)
    have hnum_le :
        (((2 * m)! : ℝ) / stirlingLeading (2 * m)) *
        (((inInCount m k)! : ℝ) / stirlingLeading (inInCount m k)) *
        (((inOutCount m k)! : ℝ) / stirlingLeading (inOutCount m k)) *
        (((9 * m)! : ℝ) / stirlingLeading (9 * m)) ≤ C ^ 4 := by
      have h1 := hC_ub (2 * m)
      have h2 := hC_ub (inInCount m k)
      have h3 := hC_ub (inOutCount m k)
      have h4 := hC_ub (9 * m)
      calc
        _ ≤ C * C * C * C :=
          mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (hsl_nn _) (by positivity))
            h3 (hsl_nn _) (by positivity)) h4 (hsl_nn _) (by positivity)
        _ = C ^ 4 := by ring
    have hden_ge : 1 ≤
        (∏ j : Fin 12, (((groupCounts m k j)! : ℝ) / stirlingLeading (groupCounts m k j))) *
          (((18 * m)! : ℝ) / stirlingLeading (18 * m)) := by
      have hp1 := one_le_prod12 _ fun j ↦ one_le_factorial_div_stirlingLeading (groupCounts m k j)
      have hp2 := one_le_factorial_div_stirlingLeading (18 * m)
      nlinarith
    calc
      _ ≤ (((2 * m)! : ℝ) / stirlingLeading (2 * m)) *
          (((inInCount m k)! : ℝ) / stirlingLeading (inInCount m k)) *
          (((inOutCount m k)! : ℝ) / stirlingLeading (inOutCount m k)) *
          (((9 * m)! : ℝ) / stirlingLeading (9 * m)) / 1 :=
        div_le_div_of_nonneg_left hnum_nn zero_lt_one hden_ge
      _ ≤ C ^ 4 := by simpa using hnum_le
  have hsq_nn : 0 ≤ sqrtPrefactor m k := by
    dsimp only [sqrtPrefactor]
    positivity
  have hsq_le : sqrtPrefactor m k ≤ 2000 * (((2 * m : ℕ) : ℝ) ^ 2) := by
    have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hterm_le : ∀ s : ℕ, s ≤ 9 * m →
        (if s = 0 then (1 : ℝ) else Real.sqrt (2 * Real.pi * s)) ≤
          Real.sqrt (36 * ((2 * m : ℕ) : ℝ)) := by
      intro s hs
      split_ifs with h0
      · rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by push_cast; linarith)
      · apply Real.sqrt_le_sqrt
        have hsR : (s : ℝ) ≤ 9 * (m : ℝ) := by exact_mod_cast hs
        push_cast
        nlinarith [Real.pi_pos]
    have hden_ge : 1 ≤
        (∏ j : Fin 12,
          if groupCounts m k j = 0 then (1 : ℝ) else Real.sqrt (2 * Real.pi * groupCounts m k j)) *
        Real.sqrt (2 * Real.pi * (18 * m : ℕ)) := by
      have hpi2 : 2 ≤ Real.pi := Real.two_le_pi
      have hp1 := one_le_prod12
        (fun j : Fin 12 ↦
          if groupCounts m k j = 0 then (1 : ℝ) else Real.sqrt (2 * Real.pi * groupCounts m k j))
        fun j ↦ by
          split_ifs with h0
          · exact le_refl 1
          · rw [← Real.sqrt_one]
            apply Real.sqrt_le_sqrt
            have hj1 : (1 : ℝ) ≤ groupCounts m k j := by exact_mod_cast Nat.pos_of_ne_zero h0
            nlinarith
      have hp2 : 1 ≤ Real.sqrt (2 * Real.pi * (18 * m : ℕ)) := by
        rw [← Real.sqrt_one]
        apply Real.sqrt_le_sqrt
        push_cast
        nlinarith
      nlinarith
    dsimp only [sqrtPrefactor]
    have h1 := hterm_le (inInCount m k) (inInCount_le_nine_mul hk_feas)
    have h2 : inOutCount m k ≤ 9 * m := by
      have := inInCount_add_inOutCount hk_feas; omega
    have h2' := hterm_le (inOutCount m k) h2
    have h3 : Real.sqrt (2 * Real.pi * (2 * m : ℕ)) ≤ Real.sqrt (36 * ((2 * m : ℕ) : ℝ)) := by
      apply Real.sqrt_le_sqrt; nlinarith [Real.pi_pos]
    have h4 : Real.sqrt (2 * Real.pi * (9 * m : ℕ)) ≤ Real.sqrt (36 * ((2 * m : ℕ) : ℝ)) := by
      apply Real.sqrt_le_sqrt; push_cast; nlinarith [Real.pi_pos]
    have hnum_le :
        (if inInCount m k = 0 then 1 else Real.sqrt (2 * Real.pi * inInCount m k)) *
        (if inOutCount m k = 0 then 1 else Real.sqrt (2 * Real.pi * inOutCount m k)) *
        Real.sqrt (2 * Real.pi * (2 * m : ℕ)) *
        Real.sqrt (2 * Real.pi * (9 * m : ℕ)) ≤
        (Real.sqrt (36 * ((2 * m : ℕ) : ℝ))) ^ 4 := by
      calc
        _ ≤ Real.sqrt (36 * ((2 * m : ℕ) : ℝ)) * Real.sqrt (36 * ((2 * m : ℕ) : ℝ)) *
            Real.sqrt (36 * ((2 * m : ℕ) : ℝ)) * Real.sqrt (36 * ((2 * m : ℕ) : ℝ)) :=
          mul_le_mul (mul_le_mul (mul_le_mul h1 h2' (by positivity) (by positivity))
            h3 (by positivity) (by positivity)) h4 (by positivity) (by positivity)
        _ = (Real.sqrt (36 * ((2 * m : ℕ) : ℝ))) ^ 4 := by ring
    have hsq4 : (Real.sqrt (36 * ((2 * m : ℕ) : ℝ))) ^ 4 ≤ 2000 * (((2 * m : ℕ) : ℝ) ^ 2) := by
      have hsq : (Real.sqrt (36 * ((2 * m : ℕ) : ℝ))) ^ 2 = 36 * ((2 * m : ℕ) : ℝ) :=
        Real.sq_sqrt (by positivity)
      have hnn2m : 0 ≤ ((2 * m : ℕ) : ℝ) ^ 2 := sq_nonneg _
      calc
        (Real.sqrt (36 * ((2 * m : ℕ) : ℝ))) ^ 4
            = ((Real.sqrt (36 * ((2 * m : ℕ) : ℝ))) ^ 2) ^ 2 := by ring
        _ = (36 * ((2 * m : ℕ) : ℝ)) ^ 2 := by rw [hsq]
        _ ≤ 2000 * (((2 * m : ℕ) : ℝ) ^ 2) := by nlinarith
    calc
      _ ≤ ((if inInCount m k = 0 then 1 else Real.sqrt (2 * Real.pi * inInCount m k)) *
          (if inOutCount m k = 0 then 1 else Real.sqrt (2 * Real.pi * inOutCount m k)) *
          Real.sqrt (2 * Real.pi * (2 * m : ℕ)) *
          Real.sqrt (2 * Real.pi * (9 * m : ℕ))) / 1 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_one hden_ge
      _ ≤ 2000 * (((2 * m : ℕ) : ℝ) ^ 2) := by simpa using hnum_le.trans hsq4
  have hexp_pos : 0 ≤ Real.exp (((2 * m : ℕ) : ℝ) * exponentF (scaledConfig m k)) :=
    (Real.exp_pos _).le
  calc
    stirlingRatio m k * sqrtPrefactor m k *
        Real.exp (((2 * m : ℕ) : ℝ) * exponentF (scaledConfig m k))
      ≤ (C ^ 4 * (2000 * (((2 * m : ℕ) : ℝ) ^ 2))) *
          Real.exp (((2 * m : ℕ) : ℝ) * exponentF (scaledConfig m k)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hst_le hsq_le hsq_nn (by positivity)) hexp_pos
    _ = (C ^ 4 * 2000) * (((2 * m : ℕ) : ℝ) ^ 2) *
          Real.exp (((2 * m : ℕ) : ℝ) * exponentF (scaledConfig m k)) := by ring

private lemma mem_polytopeJ_of_norm_sub_zHat_le {z : Fin 9 → ℝ}
    (hz : ∀ i : Fin 9, |z i - zHat i| ≤ 1 / 1000) :
    z ∈ polytopeJ := by
  have h0 := abs_le.mp (hz 0); have h1 := abs_le.mp (hz 1); have h2 := abs_le.mp (hz 2)
  have h3 := abs_le.mp (hz 3); have h4 := abs_le.mp (hz 4); have h5 := abs_le.mp (hz 5)
  have h6 := abs_le.mp (hz 6); have h7 := abs_le.mp (hz 7); have h8 := abs_le.mp (hz 8)
  have hnonneg : ∀ i : Fin 9, 0 ≤ z i := by
    rintro ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | k, hk⟩
    · change 0 ≤ z 0; simp only [zHat_apply] at h0; linarith
    · change 0 ≤ z 1; simp only [zHat_apply] at h1; linarith
    · change 0 ≤ z 2; simp only [zHat_apply] at h2; linarith
    · change 0 ≤ z 3; simp only [zHat_apply] at h3; linarith
    · change 0 ≤ z 4; simp only [zHat_apply] at h4; linarith
    · change 0 ≤ z 5; simp only [zHat_apply] at h5; linarith
    · change 0 ≤ z 6; simp only [zHat_apply] at h6; linarith
    · change 0 ≤ z 7; simp only [zHat_apply] at h7; linarith
    · change 0 ≤ z 8; simp only [zHat_apply] at h8; linarith
    · omega
  refine ⟨hnonneg, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [zHat_apply] at * <;> linarith

private lemma mem_feasibleRegion_of_mem_natLatticeBox {m : ℕ} (hm : 1 ≤ m) {R : ℝ}
    (hR : R ≤ 1 / 1000) {k : Fin 9 → ℕ}
    (hk : k ∈ Asymptotics.natLatticeBox (2 * m) zHat R) :
    k ∈ feasibleRegion m := by
  have h2m_ne : 2 * m ≠ 0 := by omega
  have hbox := ((Asymptotics.mem_natLatticeBox_iff h2m_ne).mp hk).2
  have hz_mem : scaledConfig m k ∈ polytopeJ := by
    refine mem_polytopeJ_of_norm_sub_zHat_le fun i ↦ ?_
    have hi := hbox i
    rw [scaledConfig_def]
    push_cast at hi
    exact hi.trans hR
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  rcases hz_mem with ⟨_, h0, h12, h78, h34, h56⟩
  simp only [scaledConfig_def] at h0 h12 h78 h34 h56
  rw [mem_feasibleRegion]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : (k 0 : ℝ) ≤ m := by
      rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)] at h0; linarith
    exact_mod_cast this
  · have : (k 1 : ℝ) + (k 2 : ℝ) ≤ (k 0 : ℝ) := by
      rw [← add_div, div_le_div_iff₀ hm_pos hm_pos] at h12; nlinarith
    exact_mod_cast this
  · have : (k 7 : ℝ) + (k 8 : ℝ) ≤ (k 0 : ℝ) := by
      rw [← add_div, div_le_div_iff₀ hm_pos hm_pos] at h78; nlinarith
    exact_mod_cast this
  · have : (k 3 : ℝ) + (k 4 : ℝ) + (k 0 : ℝ) ≤ m := by
      field_simp [hm_pos.ne'] at h34
      linarith
    have hnat : k 3 + k 4 + k 0 ≤ m := by exact_mod_cast this
    omega
  · have : (k 5 : ℝ) + (k 6 : ℝ) + (k 0 : ℝ) ≤ m := by
      field_simp [hm_pos.ne'] at h56
      linarith
    have hnat : k 5 + k 6 + k 0 ≤ m := by exact_mod_cast this
    omega

private lemma interior_counts_lower_bound {m : ℕ} (hm : 1 ≤ m) {R : ℝ}
    (hR : R ≤ 1 / 1000) {k : Fin 9 → ℕ}
    (hk : k ∈ Asymptotics.natLatticeBox (2 * m) zHat R) :
    (m : ℝ) / 150 ≤ (inInCount m k : ℝ) ∧
    (m : ℝ) / 150 ≤ (inOutCount m k : ℝ) ∧
    (∀ j : Fin 12, (m : ℝ) / 150 ≤ (groupCounts m k j : ℝ)) := by
  have hk_feas := mem_feasibleRegion.mp (mem_feasibleRegion_of_mem_natLatticeBox hm hR hk)
  have h2m_ne : 2 * m ≠ 0 := by omega
  have hbox := ((Asymptotics.mem_natLatticeBox_iff h2m_ne).mp hk).2
  have hz : ∀ i : Fin 9, |scaledConfig m k i - zHat i| ≤ 1 / 1000 := by
    intro i
    have hi := hbox i
    rw [scaledConfig_def]
    push_cast at hi
    exact hi.trans hR
  have h0 := abs_le.mp (hz 0); have h1 := abs_le.mp (hz 1); have h2 := abs_le.mp (hz 2)
  have h3 := abs_le.mp (hz 3); have h4 := abs_le.mp (hz 4); have h5 := abs_le.mp (hz 5)
  have h6 := abs_le.mp (hz 6); have h7 := abs_le.mp (hz 7); have h8 := abs_le.mp (hz 8)
  have hn_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by push_cast; positivity
  have hw_low : ∀ j : Fin 12, (1 / 300 : ℝ) ≤ groupWeights (scaledConfig m k) j := by
    intro j
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, groupWeights_apply, zHat_apply] at * <;>
      linarith
  have hb_low : 2 ≤ bLinear (scaledConfig m k) ∧ bLinear (scaledConfig m k) ≤ 5 / 2 := by
    simp only [bLinear_def, zHat_apply] at *; constructor <;> linarith
  have hgc_cast : ∀ j : Fin 12,
      (groupCounts m k j : ℝ) = ((2 * m : ℕ) : ℝ) * groupWeights (scaledConfig m k) j := by
    rcases hk_feas with ⟨h0', h12', h78', h34', h56'⟩
    intro j
    have hsub1 : (k 0 - k 1 - k 2 : ℕ) = (k 0 : ℝ) - (k 1 : ℝ) - (k 2 : ℝ) := by
      have : (k 0 - k 1 - k 2 : ℕ) + k 1 + k 2 = k 0 := by omega
      have hR' : ((k 0 - k 1 - k 2 : ℕ) : ℝ) + k 1 + k 2 = k 0 := by exact_mod_cast this
      linarith
    have hsub2 : (k 0 - k 7 - k 8 : ℕ) = (k 0 : ℝ) - (k 7 : ℝ) - (k 8 : ℝ) := by
      have : (k 0 - k 7 - k 8 : ℕ) + k 7 + k 8 = k 0 := by omega
      have hR' : ((k 0 - k 7 - k 8 : ℕ) : ℝ) + k 7 + k 8 = k 0 := by exact_mod_cast this
      linarith
    have hsub3 : (m - k 0 - k 3 - k 4 : ℕ) = (m : ℝ) - (k 0 : ℝ) - (k 3 : ℝ) - (k 4 : ℝ) := by
      have : (m - k 0 - k 3 - k 4 : ℕ) + k 0 + k 3 + k 4 = m := by omega
      have hR' : ((m - k 0 - k 3 - k 4 : ℕ) : ℝ) + k 0 + k 3 + k 4 = m := by exact_mod_cast this
      linarith
    have hsub4 : (m - k 0 - k 5 - k 6 : ℕ) = (m : ℝ) - (k 0 : ℝ) - (k 5 : ℝ) - (k 6 : ℝ) := by
      have : (m - k 0 - k 5 - k 6 : ℕ) + k 0 + k 5 + k 6 = m := by omega
      have hR' : ((m - k 0 - k 5 - k 6 : ℕ) : ℝ) + k 0 + k 5 + k 6 = m := by exact_mod_cast this
      linarith
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        groupCounts_apply, groupWeights_apply, scaledConfig_def,
        hsub1, hsub2, hsub3, hsub4] <;>
      push_cast <;> field_simp [hn_pos.ne']
  have hin_cast : (inInCount m k : ℝ) = ((2 * m : ℕ) : ℝ) * bLinear (scaledConfig m k) := by
    have hZ : ((inInCount m k : ℕ) : ℝ) = ((inInCount m k : ℤ) : ℝ) := by norm_cast
    rw [hZ, inInCount_cast_int hk_feas]
    push_cast
    simp only [bLinear_def, scaledConfig_def]
    field_simp [hn_pos.ne']
    ring
  have hout_cast :
      (inOutCount m k : ℝ) = ((2 * m : ℕ) : ℝ) * (9 / 2 - bLinear (scaledConfig m k)) := by
    have hsum := inInCount_add_inOutCount hk_feas
    have hsumR : (inInCount m k : ℝ) + (inOutCount m k : ℝ) = 9 * (m : ℝ) := by exact_mod_cast hsum
    rw [hin_cast] at hsumR
    push_cast at hsumR ⊢
    linarith
  refine ⟨?_, ?_, fun j ↦ ?_⟩
  · rw [hin_cast]; push_cast; nlinarith [hb_low.1]
  · rw [hout_cast]; push_cast; nlinarith [hb_low.2]
  · rw [hgc_cast j]; push_cast; nlinarith [hw_low j]

private lemma sqrtPrefactor_eq_prefactorG0 {m : ℕ} (hm : 1 ≤ m) {R : ℝ}
    (hR : R ≤ 1 / 1000) {k : Fin 9 → ℕ}
    (hk : k ∈ Asymptotics.natLatticeBox (2 * m) zHat R) :
    sqrtPrefactor m k =
      ((2 * m : ℕ) : ℝ) ^ (-(9 : ℝ) / 2) * prefactorG0 (scaledConfig m k) := by
  have hk_feas := mem_feasibleRegion.mp (mem_feasibleRegion_of_mem_natLatticeBox hm hR hk)
  obtain ⟨hin_low, hout_low, hgc_low⟩ := interior_counts_lower_bound hm hR hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by push_cast; positivity
  have hin_ne : inInCount m k ≠ 0 := by
    intro h0; rw [h0] at hin_low; norm_num at hin_low; linarith
  have hout_ne : inOutCount m k ≠ 0 := by
    intro h0; rw [h0] at hout_low; norm_num at hout_low; linarith
  have hgc_ne : ∀ j : Fin 12, groupCounts m k j ≠ 0 := by
    intro j h0; have := hgc_low j; rw [h0] at this; norm_num at this; linarith
  have hgc_cast : ∀ j : Fin 12,
      (groupCounts m k j : ℝ) = ((2 * m : ℕ) : ℝ) * groupWeights (scaledConfig m k) j := by
    rcases hk_feas with ⟨h0', h12', h78', h34', h56'⟩
    intro j
    have hsub1 : (k 0 - k 1 - k 2 : ℕ) = (k 0 : ℝ) - (k 1 : ℝ) - (k 2 : ℝ) := by
      have : (k 0 - k 1 - k 2 : ℕ) + k 1 + k 2 = k 0 := by omega
      have hR' : ((k 0 - k 1 - k 2 : ℕ) : ℝ) + k 1 + k 2 = k 0 := by exact_mod_cast this
      linarith
    have hsub2 : (k 0 - k 7 - k 8 : ℕ) = (k 0 : ℝ) - (k 7 : ℝ) - (k 8 : ℝ) := by
      have : (k 0 - k 7 - k 8 : ℕ) + k 7 + k 8 = k 0 := by omega
      have hR' : ((k 0 - k 7 - k 8 : ℕ) : ℝ) + k 7 + k 8 = k 0 := by exact_mod_cast this
      linarith
    have hsub3 : (m - k 0 - k 3 - k 4 : ℕ) = (m : ℝ) - (k 0 : ℝ) - (k 3 : ℝ) - (k 4 : ℝ) := by
      have : (m - k 0 - k 3 - k 4 : ℕ) + k 0 + k 3 + k 4 = m := by omega
      have hR' : ((m - k 0 - k 3 - k 4 : ℕ) : ℝ) + k 0 + k 3 + k 4 = m := by exact_mod_cast this
      linarith
    have hsub4 : (m - k 0 - k 5 - k 6 : ℕ) = (m : ℝ) - (k 0 : ℝ) - (k 5 : ℝ) - (k 6 : ℝ) := by
      have : (m - k 0 - k 5 - k 6 : ℕ) + k 0 + k 5 + k 6 = m := by omega
      have hR' : ((m - k 0 - k 5 - k 6 : ℕ) : ℝ) + k 0 + k 5 + k 6 = m := by exact_mod_cast this
      linarith
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        groupCounts_apply, groupWeights_apply, scaledConfig_def,
        hsub1, hsub2, hsub3, hsub4] <;>
      push_cast <;> field_simp [hn_pos.ne']
  have hin_cast : (inInCount m k : ℝ) = ((2 * m : ℕ) : ℝ) * bLinear (scaledConfig m k) := by
    have hZ : ((inInCount m k : ℕ) : ℝ) = ((inInCount m k : ℤ) : ℝ) := by norm_cast
    rw [hZ, inInCount_cast_int hk_feas]
    push_cast
    simp only [bLinear_def, scaledConfig_def]
    field_simp [hn_pos.ne']
    ring
  have hout_cast :
      (inOutCount m k : ℝ) = ((2 * m : ℕ) : ℝ) * (9 / 2 - bLinear (scaledConfig m k)) := by
    have hsum := inInCount_add_inOutCount hk_feas
    have hsumR : (inInCount m k : ℝ) + (inOutCount m k : ℝ) = 9 * (m : ℝ) := by exact_mod_cast hsum
    rw [hin_cast] at hsumR
    push_cast at hsumR ⊢
    linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hb_pos : 0 < bLinear (scaledConfig m k) := by
    have h1 : 0 < ((2 * m : ℕ) : ℝ) * bLinear (scaledConfig m k) := by
      rw [← hin_cast]; exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hin_ne)
    exact (mul_pos_iff_of_pos_left hn_pos).mp h1
  have hb'_pos : 0 < 9 / 2 - bLinear (scaledConfig m k) := by
    have h1 : 0 < ((2 * m : ℕ) : ℝ) * (9 / 2 - bLinear (scaledConfig m k)) := by
      rw [← hout_cast]; exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hout_ne)
    exact (mul_pos_iff_of_pos_left hn_pos).mp h1
  have hw_pos : ∀ j : Fin 12, 0 < groupWeights (scaledConfig m k) j := by
    intro j
    have h1 : 0 < ((2 * m : ℕ) : ℝ) * groupWeights (scaledConfig m k) j := by
      rw [← hgc_cast j]; exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hgc_ne j))
    exact (mul_pos_iff_of_pos_left hn_pos).mp h1
  -- Square both positive sides to eliminate all square roots
  have hsq_eq : (sqrtPrefactor m k) ^ 2 =
      (((2 * m : ℕ) : ℝ) ^ (-(9 : ℝ) / 2) * prefactorG0 (scaledConfig m k)) ^ 2 := by
    dsimp only [sqrtPrefactor]
    rw [prefactorG0_def]
    simp only [hin_ne, hout_ne, hgc_ne, ↓reduceIte]
    rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, ← Finset.prod_pow,
      mul_pow, div_pow, mul_pow, ← Finset.prod_pow]
    have hsq_nn : ∀ x : ℝ, 0 ≤ x → Real.sqrt x ^ 2 = x := fun _ hx ↦ Real.sq_sqrt hx
    rw [hsq_nn _ (by positivity), hsq_nn _ (by positivity), hsq_nn _ (by positivity),
      hsq_nn _ (by positivity), hsq_nn _ (by positivity),
      hsq_nn _ (mul_nonneg hb_pos.le (by linarith)),
      hsq_nn _ (by positivity)]
    have hp_gc : (∏ x : Fin 12, Real.sqrt (2 * Real.pi * (groupCounts m k x : ℝ)) ^ 2) =
        ∏ x : Fin 12, (2 * Real.pi * (groupCounts m k x : ℝ)) :=
      Finset.prod_congr rfl fun x _ ↦ Real.sq_sqrt (by positivity)
    have hp_gw : (∏ x : Fin 12, Real.sqrt (groupWeights (scaledConfig m k) x) ^ 2) =
        ∏ x : Fin 12, groupWeights (scaledConfig m k) x :=
      Finset.prod_congr rfl fun x _ ↦ Real.sq_sqrt (hw_pos x).le
    rw [hp_gc, hp_gw, hin_cast, hout_cast]
    simp_rw [hgc_cast]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hrpow_sq : (((2 * m : ℕ) : ℝ) ^ (-(9 : ℝ) / 2)) ^ 2 = ((2 * m : ℕ) : ℝ)⁻¹ ^ 9 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      have h9 : -(9 : ℝ) / 2 * (2 : ℕ) = -((9 : ℕ) : ℝ) := by norm_num
      rw [h9, Real.rpow_neg hn_pos.le, Real.rpow_natCast]
      field_simp [hn_pos.ne']
    rw [hrpow_sq]
    have h9m_eq : ((9 * m : ℕ) : ℝ) = (9 / 2) * ((2 * m : ℕ) : ℝ) := by push_cast; ring
    have h18m_eq : ((18 * m : ℕ) : ℝ) = 9 * ((2 * m : ℕ) : ℝ) := by push_cast; ring
    rw [h9m_eq, h18m_eq]
    have hprod_ne : (∏ j : Fin 12, groupWeights (scaledConfig m k) j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hw_pos j).ne'
    field_simp [hn_pos.ne', hpi_pos.ne', hprod_ne]
    ring
  have h_eq := congrArg Real.sqrt hsq_eq
  rwa [Real.sqrt_sq (by dsimp only [sqrtPrefactor]; positivity),
    Real.sqrt_sq (by rw [prefactorG0_def]; positivity)] at h_eq

/-- Truncation radius $R_m = (2m)^{-2/5}$ for the local Gaussian window $J_0$. -/
private noncomputable def laplaceRadius (m : ℕ) : ℝ :=
  ((2 * m : ℕ) : ℝ) ^ (-(2 / 5 : ℝ))

private lemma tendsto_laplaceRadius_zero : Tendsto laplaceRadius atTop (𝓝 0) := by
  have h2m : Tendsto (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun m hm ↦ by omega⟩)
  exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp h2m

private lemma tendsto_sqrt_mul_laplaceRadius :
    Tendsto (fun m : ℕ ↦ Real.sqrt ((2 * m : ℕ) : ℝ) * laplaceRadius m) atTop atTop := by
  have h2m : Tendsto (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun m hm ↦ by omega⟩)
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp h2m
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only [Function.comp_apply, laplaceRadius]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
  congr 1
  norm_num

/-- Local relative approximation error $\varepsilon_{m, \mathbf{k}}$ inside
`natLatticeBox (2 * m) zHat (laplaceRadius m)`. -/
private noncomputable def localLaplaceErr (m : ℕ) (k : Fin 9 → ℕ) : ℝ :=
  stirlingRatio m k * (prefactorG0 (scaledConfig m k) / prefactorG0 zHat) *
    Real.exp (((2 * m : ℕ) : ℝ) *
      (exponentF (scaledConfig m k) -
        (exponentF zHat - (1 / 2 : ℝ) *
          dotProduct (fun i ↦ (k i : ℝ) / ((2 * m : ℕ) : ℝ) - zHat i)
            (negHessianB.mulVec (fun i ↦ (k i : ℝ) / ((2 * m : ℕ) : ℝ) - zHat i))))) - 1

private lemma prefactorG0_zHat_pos : 0 < prefactorG0 zHat := by
  rw [prefactorG0_zHat]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma continuousAt_prefactorG0_zHat : ContinuousAt prefactorG0 zHat := by
  have heq : prefactorG0 = fun z : Fin 9 → ℝ ↦
      Real.sqrt (bLinear z * (9 - 2 * bLinear z)) /
        (Real.sqrt (2048 * Real.pi ^ 9) * ∏ j : Fin 12, Real.sqrt (groupWeights z j)) :=
    funext prefactorG0_def
  rw [heq]
  refine ContinuousAt.div ?_ ?_ ?_
  · refine Continuous.continuousAt (Real.continuous_sqrt.comp ?_)
    have hb : Continuous bLinear := by
      have hbe : bLinear = fun z : Fin 9 → ℝ ↦
          2 * z 1 + 2 * z 7 + z 2 - z 4 - z 6 + z 8 + 2 + z 0 - 2 * z 3 - 2 * z 5 :=
        funext bLinear_def
      rw [hbe]; continuity
    exact hb.mul (continuous_const.sub (continuous_const.mul hb))
  · refine ContinuousAt.mul continuousAt_const ?_
    have hgw : ∀ j : Fin 12, Continuous fun z : Fin 9 → ℝ ↦ Real.sqrt (groupWeights z j) := by
      intro j
      refine Real.continuous_sqrt.comp ?_
      fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, groupWeights_apply] <;>
        continuity
    have hu12 : (Finset.univ : Finset (Fin 12)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by
      decide
    have hprod : Continuous fun z : Fin 9 → ℝ ↦ ∏ j : Fin 12, Real.sqrt (groupWeights z j) := by
      have heq_p : (fun z : Fin 9 → ℝ ↦ ∏ j : Fin 12, Real.sqrt (groupWeights z j)) =
          fun z : Fin 9 → ℝ ↦ Real.sqrt (groupWeights z 0) * (Real.sqrt (groupWeights z 1) *
            (Real.sqrt (groupWeights z 2) * (Real.sqrt (groupWeights z 3) *
              (Real.sqrt (groupWeights z 4) * (Real.sqrt (groupWeights z 5) *
                (Real.sqrt (groupWeights z 6) * (Real.sqrt (groupWeights z 7) *
                  (Real.sqrt (groupWeights z 8) * (Real.sqrt (groupWeights z 9) *
                    (Real.sqrt (groupWeights z 10) * Real.sqrt (groupWeights z 11))))))))))) := by
        ext z
        rw [hu12]
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
          not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
      rw [heq_p]
      exact (hgw 0).mul ((hgw 1).mul ((hgw 2).mul ((hgw 3).mul ((hgw 4).mul ((hgw 5).mul
        ((hgw 6).mul ((hgw 7).mul ((hgw 8).mul ((hgw 9).mul ((hgw 10).mul (hgw 11)))))))))))
    exact hprod.continuousAt
  · have hpi : 0 < Real.pi := Real.pi_pos
    have hw : ∀ j : Fin 12, 0 < groupWeights zHat j := by
      intro j
      fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, groupWeights_apply, zHat_apply] <;>
        norm_num
    exact (mul_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 2048) (pow_pos hpi 9)))
      (Finset.prod_pos fun j _ ↦ Real.sqrt_pos.mpr (hw j))).ne'

private lemma localLaplaceErr_spec {m : ℕ} (hm : 1 ≤ m) {k : Fin 9 → ℕ}
    (hk : k ∈ Asymptotics.natLatticeBox (2 * m) zHat (laplaceRadius m))
    (hR : laplaceRadius m ≤ 1 / 1000) :
    secondMomentTerm m k =
      (1 + localLaplaceErr m k) * prefactorG0 zHat * ((2 * m : ℕ) : ℝ) ^ (-(9 : ℝ) / 2) *
        Real.exp (((2 * m : ℕ) : ℝ) * exponentF zHat -
          ((2 * m : ℕ) : ℝ) / 2 *
            dotProduct (fun i ↦ (k i : ℝ) / ((2 * m : ℕ) : ℝ) - zHat i)
              (negHessianB.mulVec (fun i ↦ (k i : ℝ) / ((2 * m : ℕ) : ℝ) - zHat i))) := by
  have hk_feas := mem_feasibleRegion.mp (mem_feasibleRegion_of_mem_natLatticeBox hm hR hk)
  rw [secondMomentTerm_eq_prod hm hk_feas, sqrtPrefactor_eq_prefactorG0 hm hR hk]
  have hg_ne : prefactorG0 zHat ≠ 0 := prefactorG0_zHat_pos.ne'
  dsimp only [localLaplaceErr]
  have hexp_split :
      Real.exp (((2 * m : ℕ) : ℝ) * exponentF (scaledConfig m k)) =
      Real.exp (((2 * m : ℕ) : ℝ) *
        (exponentF (scaledConfig m k) -
          (exponentF zHat - (1 / 2 : ℝ) *
            dotProduct (fun i ↦ (k i : ℝ) / ((2 * m : ℕ) : ℝ) - zHat i)
              (negHessianB.mulVec (fun i ↦ (k i : ℝ) / ((2 * m : ℕ) : ℝ) - zHat i))))) *
      Real.exp (((2 * m : ℕ) : ℝ) * exponentF zHat -
        ((2 * m : ℕ) : ℝ) / 2 *
          dotProduct (fun i ↦ (k i : ℝ) / ((2 * m : ℕ) : ℝ) - zHat i)
            (negHessianB.mulVec (fun i ↦ (k i : ℝ) / ((2 * m : ℕ) : ℝ) - zHat i))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp_split]
  have h1 : 1 + (stirlingRatio m k * (prefactorG0 (scaledConfig m k) / prefactorG0 zHat) *
      Real.exp (((2 * m : ℕ) : ℝ) *
        (exponentF (scaledConfig m k) -
          (exponentF zHat - (1 / 2 : ℝ) *
            dotProduct (fun i ↦ (k i : ℝ) / ((2 * m : ℕ) : ℝ) - zHat i)
              (negHessianB.mulVec (fun i ↦ (k i : ℝ) / ((2 * m : ℕ) : ℝ) - zHat i))))) - 1) =
      stirlingRatio m k * (prefactorG0 (scaledConfig m k) / prefactorG0 zHat) *
        Real.exp (((2 * m : ℕ) : ℝ) *
          (exponentF (scaledConfig m k) -
            (exponentF zHat - (1 / 2 : ℝ) *
              dotProduct (fun i ↦ (k i : ℝ) / ((2 * m : ℕ) : ℝ) - zHat i)
                (negHessianB.mulVec (fun i ↦ (k i : ℝ) / ((2 * m : ℕ) : ℝ) - zHat i))))) := by
    ring
  rw [h1]
  field_simp [hg_ne]

private lemma abs_mul_three_sub_one_le {a b c δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4)
    (ha : |a - 1| ≤ δ) (hb : |b - 1| ≤ δ) (hc : |c - 1| ≤ δ) :
    |a * b * c - 1| ≤ 7 * δ := by
  set x := a - 1
  set y := b - 1
  set z := c - 1
  have habc : a * b * c - 1 = x + y + z + x * y + y * z + z * x + x * y * z := by
    dsimp only [x, y, z]; ring
  have hxy : |x * y| ≤ δ := by
    rw [abs_mul]
    calc |x| * |y| ≤ δ * δ := mul_le_mul ha hb (abs_nonneg _) hδ0
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (by linarith) hδ0
      _ = δ := mul_one δ
  have hyz : |y * z| ≤ δ := by
    rw [abs_mul]
    calc |y| * |z| ≤ δ * δ := mul_le_mul hb hc (abs_nonneg _) hδ0
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (by linarith) hδ0
      _ = δ := mul_one δ
  have hzx : |z * x| ≤ δ := by
    rw [abs_mul]
    calc |z| * |x| ≤ δ * δ := mul_le_mul hc ha (abs_nonneg _) hδ0
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (by linarith) hδ0
      _ = δ := mul_one δ
  have hxyz : |x * y * z| ≤ δ := by
    rw [abs_mul]
    calc |x * y| * |z| ≤ δ * δ := mul_le_mul hxy hc (abs_nonneg _) hδ0
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (by linarith) hδ0
      _ = δ := mul_one δ
  rw [habc]
  have t1 := abs_add_le (x + y + z + x * y + y * z + z * x) (x * y * z)
  have t2 := abs_add_le (x + y + z + x * y + y * z) (z * x)
  have t3 := abs_add_le (x + y + z + x * y) (y * z)
  have t4 := abs_add_le (x + y + z) (x * y)
  have t5 := abs_add_le (x + y) z
  have t6 := abs_add_le x y
  linarith

private lemma eventually_localLaplaceErr_le :
    ∀ ε > 0, ∀ᶠ m : ℕ in atTop,
      ∀ k ∈ Asymptotics.natLatticeBox (2 * m) zHat (laplaceRadius m),
        |localLaplaceErr m k| ≤ ε := by
  intro ε hε
  let δ : ℝ := min (1 / 4) (ε / 7)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have h7δ_le : 7 * δ ≤ ε := by linarith [min_le_right (1 / 4 : ℝ) (ε / 7)]
  -- 1. Uniform Stirling factor proximity
  let η₁ : ℝ := min (1 / 4) (δ / 30000)
  have hη₁_pos : 0 < η₁ := lt_min (by norm_num) (by positivity)
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp
    (Filter.Tendsto.eventually tendsto_factorial_div_stirlingLeading
      (Metric.closedBall_mem_nhds (1 : ℝ) hη₁_pos))
  -- 2. Continuity of `prefactorG0` at `zHat`
  let η₂ : ℝ := prefactorG0 zHat * δ
  have hη₂_pos : 0 < η₂ := mul_pos prefactorG0_zHat_pos hδ_pos
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp continuousAt_prefactorG0_zHat η₂ hη₂_pos
  -- 3. Continuity of `Real.exp` at `0`
  obtain ⟨τ, hτ_pos, hτ⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_exp.continuousAt (x := 0)) δ hδ_pos
  have hR_small : ∀ᶠ m : ℕ in atTop,
      laplaceRadius m ≤ min (1 / 1000) (ρ / 2) :=
    tendsto_laplaceRadius_zero.eventually
      (Iic_mem_nhds (lt_min (by norm_num) (by positivity)))
  have h2m_neg15 : Tendsto (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ) ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
      (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun m hm ↦ by omega⟩))
  have htay_small : ∀ᶠ m : ℕ in atTop,
      405000000 * ((2 * m : ℕ) : ℝ) ^ (-(1 / 5 : ℝ)) ≤ τ / 2 :=
    (h2m_neg15.const_mul 405000000).eventually (Iic_mem_nhds (by linarith))
  filter_upwards [eventually_ge_atTop (max 1 (150 * S₀ + 150)), hR_small, htay_small] with
    m hm_big hR_bd htay_bd k hk
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm_big
  have hmS₀ : 150 * S₀ + 150 ≤ m := (le_max_right _ _).trans hm_big
  have hR_1000 : laplaceRadius m ≤ 1 / 1000 := hR_bd.trans (min_le_left _ _)
  have hR_ρ : laplaceRadius m ≤ ρ / 2 := hR_bd.trans (min_le_right _ _)
  have h2m_ne : 2 * m ≠ 0 := by omega
  have hbox := ((Asymptotics.mem_natLatticeBox_iff h2m_ne).mp hk).2
  -- Bound 1: `|stirlingRatio m k - 1| ≤ δ`
  obtain ⟨hin_low, hout_low, hgc_low⟩ := interior_counts_lower_bound hm1 hR_1000 hk
  have hS₀_le_m150 : (S₀ : ℝ) ≤ (m : ℝ) / 150 := by
    have : (150 * S₀ + 150 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmS₀
    linarith
  have hst_close : ∀ s : ℕ, S₀ ≤ s → |(s ! : ℝ) / stirlingLeading s - 1| ≤ η₁ := fun s hs ↦ by
    simpa [Real.dist_eq] using hS₀ s hs
  have hst_2m : |((2 * m)! : ℝ) / stirlingLeading (2 * m) - 1| ≤ η₁ :=
    hst_close (2 * m) (by omega)
  have hst_9m : |((9 * m)! : ℝ) / stirlingLeading (9 * m) - 1| ≤ η₁ :=
    hst_close (9 * m) (by omega)
  have hst_18m : |((18 * m)! : ℝ) / stirlingLeading (18 * m) - 1| ≤ η₁ :=
    hst_close (18 * m) (by omega)
  have hst_in : |((inInCount m k)! : ℝ) / stirlingLeading (inInCount m k) - 1| ≤ η₁ :=
    hst_close (inInCount m k) (by exact_mod_cast hS₀_le_m150.trans hin_low)
  have hst_out : |((inOutCount m k)! : ℝ) / stirlingLeading (inOutCount m k) - 1| ≤ η₁ :=
    hst_close (inOutCount m k) (by exact_mod_cast hS₀_le_m150.trans hout_low)
  have hst_gc : ∀ j : Fin 12,
      |((groupCounts m k j)! : ℝ) / stirlingLeading (groupCounts m k j) - 1| ≤ η₁ :=
    fun j ↦ hst_close (groupCounts m k j) (by exact_mod_cast hS₀_le_m150.trans (hgc_low j))
  have hst_ratio_bd : |stirlingRatio m k - 1| ≤ δ := by
    have hη₁_le : η₁ ≤ 1 / 4 := min_le_left _ _
    have hη₁_δ : 30000 * η₁ ≤ δ := by linarith [min_le_right (1 / 4 : ℝ) (δ / 30000)]
    have hη_sq : η₁ ^ 2 ≤ η₁ := by
      calc η₁ ^ 2 = η₁ * η₁ := sq η₁
        _ ≤ η₁ * 1 := mul_le_mul_of_nonneg_left (by linarith) hη₁_pos.le
        _ = η₁ := mul_one η₁
    have habs_mul2 : ∀ {a b δ' : ℝ}, 0 ≤ δ' → δ' ≤ 1 → |a - 1| ≤ δ' → |b - 1| ≤ δ' →
        |a * b - 1| ≤ 3 * δ' := by
      intro a b δ' h0 h1 ha hb
      have hmul : |(a - 1) * (b - 1)| ≤ δ' := by
        rw [abs_mul]
        calc |a - 1| * |b - 1| ≤ δ' * δ' := mul_le_mul ha hb (abs_nonneg _) h0
          _ ≤ δ' * 1 := mul_le_mul_of_nonneg_left h1 h0
          _ = δ' := mul_one δ'
      have heq : a * b - 1 = (a - 1) + (b - 1) + (a - 1) * (b - 1) := by ring
      rw [heq]
      linarith [abs_add_le ((a - 1) + (b - 1)) ((a - 1) * (b - 1)), abs_add_le (a - 1) (b - 1)]
    set num : ℝ := (((2 * m)! : ℝ) / stirlingLeading (2 * m)) *
      (((inInCount m k)! : ℝ) / stirlingLeading (inInCount m k)) *
      (((inOutCount m k)! : ℝ) / stirlingLeading (inOutCount m k)) *
      (((9 * m)! : ℝ) / stirlingLeading (9 * m))
    set den : ℝ :=
      (∏ j : Fin 12, (((groupCounts m k j)! : ℝ) / stirlingLeading (groupCounts m k j))) *
        (((18 * m)! : ℝ) / stirlingLeading (18 * m))
    have hnum_close : |num - 1| ≤ 27 * η₁ := by
      have h12 := habs_mul2 hη₁_pos.le (by linarith) hst_2m hst_in
      have h123 := habs_mul2 (by positivity) (by linarith) h12 (hst_out.trans (by linarith))
      have h1234 := habs_mul2 (by positivity) (by linarith) h123 (hst_9m.trans (by linarith))
      dsimp only [num]
      linarith
    have hprod_close :
        |(∏ j : Fin 12, (((groupCounts m k j)! : ℝ) / stirlingLeading (groupCounts m k j))) - 1| ≤
          4100 * η₁ := by
      have hprod_fin_bounds : ∀ (n : ℕ) (f : Fin n → ℝ) (a b : ℝ), 0 ≤ a →
          (∀ j : Fin n, a ≤ f j ∧ f j ≤ b) →
          a ^ n ≤ ∏ j : Fin n, f j ∧ ∏ j : Fin n, f j ≤ b ^ n := by
        intro n
        induction n with
        | zero => intro f a b _ _; simp
        | succ n ih =>
          intro f a b ha hfb
          have hsub := ih (fun j : Fin n ↦ f j.succ) a b ha fun j ↦ hfb j.succ
          have h0 := hfb 0
          rw [Fin.prod_univ_succ, pow_succ', pow_succ']
          have hp_nn : 0 ≤ ∏ j : Fin n, f j.succ := le_trans (pow_nonneg ha n) hsub.1
          have hb_nn : 0 ≤ b := le_trans ha (le_trans h0.1 h0.2)
          refine ⟨?_, ?_⟩
          · calc a * a ^ n ≤ a * ∏ j : Fin n, f j.succ := mul_le_mul_of_nonneg_left hsub.1 ha
              _ ≤ f 0 * ∏ j : Fin n, f j.succ := mul_le_mul_of_nonneg_right h0.1 hp_nn
          · calc f 0 * ∏ j : Fin n, f j.succ ≤ f 0 * b ^ n :=
                  mul_le_mul_of_nonneg_left hsub.2 (le_trans ha h0.1)
              _ ≤ b * b ^ n := mul_le_mul_of_nonneg_right h0.2 (pow_nonneg hb_nn n)
      have hb12 := hprod_fin_bounds 12
        (fun j : Fin 12 ↦ (((groupCounts m k j)! : ℝ) / stirlingLeading (groupCounts m k j)))
        (1 - η₁) (1 + η₁) (by linarith)
        (fun j ↦ let h := abs_le.mp (hst_gc j); ⟨by linarith, by linarith⟩)
      have hge_low := hb12.1
      have hle_high := hb12.2
      have hbern : 1 - 12 * η₁ ≤ (1 - η₁) ^ 12 := by
        simpa [sub_eq_add_neg] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -η₁) 12
      have hpow12 : (1 + η₁) ^ 12 ≤ 1 + 4100 * η₁ := by
        have h2 : (1 + η₁) ^ 2 ≤ 1 + 3 * η₁ := by
          calc (1 + η₁) ^ 2 = 1 + 2 * η₁ + η₁ ^ 2 := by ring
            _ ≤ 1 + 3 * η₁ := by linarith [hη_sq]
        have h4 : (1 + η₁) ^ 4 ≤ 1 + 15 * η₁ := by
          calc (1 + η₁) ^ 4 = ((1 + η₁) ^ 2) ^ 2 := by ring
            _ ≤ (1 + 3 * η₁) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
            _ = 1 + 6 * η₁ + 9 * η₁ ^ 2 := by ring
            _ ≤ 1 + 15 * η₁ := by linarith [hη_sq]
        have h8 : (1 + η₁) ^ 8 ≤ 1 + 255 * η₁ := by
          calc (1 + η₁) ^ 8 = ((1 + η₁) ^ 4) ^ 2 := by ring
            _ ≤ (1 + 15 * η₁) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
            _ = 1 + 30 * η₁ + 225 * η₁ ^ 2 := by ring
            _ ≤ 1 + 255 * η₁ := by linarith [hη_sq]
        calc (1 + η₁) ^ 12 = (1 + η₁) ^ 8 * (1 + η₁) ^ 4 := by ring
          _ ≤ (1 + 255 * η₁) * (1 + η₁) ^ 4 := mul_le_mul_of_nonneg_right h8 (by positivity)
          _ ≤ (1 + 255 * η₁) * (1 + 15 * η₁) := mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = 1 + 270 * η₁ + 3825 * η₁ ^ 2 := by ring
          _ ≤ 1 + 4100 * η₁ := by linarith [hη_sq]
      rw [abs_le]
      constructor <;> linarith
    have hden_close : |den - 1| ≤ 12300 * η₁ := by
      have hmul := habs_mul2 (by positivity) (by linarith) hprod_close
        (hst_18m.trans (by linarith))
      dsimp only [den]
      linarith
    have hden_pos : (1 / 2 : ℝ) ≤ den := by
      linarith [(abs_le.mp hden_close).1]
    have hden_gt0 : 0 < den := by linarith
    have hratio_eq : stirlingRatio m k = num / den := rfl
    rw [hratio_eq, div_sub_one hden_gt0.ne', abs_div, abs_of_pos hden_gt0,
      div_le_iff₀ hden_gt0]
    have hnum_d := abs_sub_le num 1 den
    rw [abs_sub_comm 1 den] at hnum_d
    have hbd : |num - den| ≤ δ * |den| := by
      calc |num - den| ≤ |num - 1| + |den - 1| := hnum_d
        _ ≤ 27 * η₁ + 12300 * η₁ := add_le_add hnum_close hden_close
        _ ≤ δ * (1 / 2) := by linarith
        _ ≤ δ * den := mul_le_mul_of_nonneg_left hden_pos hδ_pos.le
        _ = δ * |den| := by rw [abs_of_pos hden_gt0]
    rwa [abs_of_pos hden_gt0] at hbd
  -- Bound 2: `|prefactorG0 (scaledConfig m k) / prefactorG0 zHat - 1| ≤ δ`
  have hg_close : |prefactorG0 (scaledConfig m k) / prefactorG0 zHat - 1| ≤ δ := by
    have hdist : dist (scaledConfig m k) zHat < ρ := by
      rw [dist_pi_lt_iff hρ_pos]
      intro i
      rw [Real.dist_eq]
      have hi : |scaledConfig m k i - zHat i| ≤ laplaceRadius m := by
        simpa [scaledConfig_def] using hbox i
      linarith
    have himg := (hρ hdist).le
    rw [Real.dist_eq] at himg
    rw [div_sub_one prefactorG0_zHat_pos.ne', abs_div, abs_of_pos prefactorG0_zHat_pos,
      div_le_iff₀ prefactorG0_zHat_pos]
    linarith
  -- Bound 3: `|Real.exp (...) - 1| ≤ δ`
  have hexp_close :
      |Real.exp (((2 * m : ℕ) : ℝ) *
        (exponentF (scaledConfig m k) -
          (exponentF zHat - (1 / 2 : ℝ) *
            dotProduct (fun i ↦ (k i : ℝ) / ((2 * m : ℕ) : ℝ) - zHat i)
              (negHessianB.mulVec (fun i ↦ (k i : ℝ) / ((2 * m : ℕ) : ℝ) - zHat i))))) - 1| ≤
        δ := by
    let y : Fin 9 → ℝ := fun i ↦ (k i : ℝ) / ((2 * m : ℕ) : ℝ) - zHat i
    have hy_1000 : ∀ i : Fin 9, |y i| ≤ 1 / 1000 := fun i ↦ (hbox i).trans hR_1000
    have hy_R : ∀ i : Fin 9, |y i| ≤ laplaceRadius m := fun i ↦ hbox i
    have hzy : zHat + y = scaledConfig m k := by
      ext i; dsimp only [y, Pi.add_apply]; rw [scaledConfig_def]; push_cast; ring
    have htay := abs_exponentF_sub_quad_le hy_1000
    rw [hzy] at htay
    have hR_nn : 0 ≤ laplaceRadius m := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hS2_le : ∑ i : Fin 9, (y i) ^ 2 ≤ 9 * (laplaceRadius m) ^ 2 := by
      calc
        ∑ i : Fin 9, (y i) ^ 2 ≤ ∑ _i : Fin 9, (laplaceRadius m) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hy_R i) 2
        _ = 9 * (laplaceRadius m) ^ 2 := by simp
    have hsqrt_le : Real.sqrt (∑ i : Fin 9, (y i) ^ 2) ≤ 3 * laplaceRadius m := by
      calc
        Real.sqrt (∑ i : Fin 9, (y i) ^ 2) ≤ Real.sqrt (9 * (laplaceRadius m) ^ 2) :=
          Real.sqrt_le_sqrt hS2_le
        _ = 3 * laplaceRadius m := by
          rw [show 9 * (laplaceRadius m) ^ 2 = (3 * laplaceRadius m) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
    have hn_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hR3 : ((2 * m : ℕ) : ℝ) * (laplaceRadius m) ^ 3 =
        ((2 * m : ℕ) : ℝ) ^ (-(1 / 5 : ℝ)) := by
      dsimp only [laplaceRadius]
      rw [← Real.rpow_natCast (((2 * m : ℕ) : ℝ) ^ (-(2 / 5 : ℝ))) 3,
        ← Real.rpow_mul hn_pos.le,
        show (-(1 / 5 : ℝ)) = 1 + (-(2 / 5 : ℝ) * (3 : ℕ)) by norm_num,
        Real.rpow_add hn_pos, Real.rpow_one]
    have harg_abs :
        |((2 * m : ℕ) : ℝ) *
          (exponentF (scaledConfig m k) -
            (exponentF zHat - (1 / 2 : ℝ) * dotProduct y (negHessianB.mulVec y)))| < τ := by
      rw [abs_mul, abs_of_pos hn_pos]
      have h1 :
          15000000 * Real.sqrt (∑ i : Fin 9, (y i) ^ 2) * ∑ i : Fin 9, (y i) ^ 2 ≤
            405000000 * (laplaceRadius m) ^ 3 := by
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul hsqrt_le hS2_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
          (by norm_num : (0 : ℝ) ≤ 15000000)
        linarith [show 15000000 * (3 * laplaceRadius m * (9 * laplaceRadius m ^ 2)) =
          405000000 * laplaceRadius m ^ 3 by ring]
      calc
        ((2 * m : ℕ) : ℝ) *
            |exponentF (scaledConfig m k) -
              (exponentF zHat - (1 / 2 : ℝ) * dotProduct y (negHessianB.mulVec y))|
          ≤ ((2 * m : ℕ) : ℝ) * (405000000 * (laplaceRadius m) ^ 3) :=
            mul_le_mul_of_nonneg_left (htay.trans h1) hn_pos.le
        _ = 405000000 * ((2 * m : ℕ) : ℝ) ^ (-(1 / 5 : ℝ)) := by
            rw [← hR3]; ring
        _ ≤ τ / 2 := htay_bd
        _ < τ := half_lt_self hτ_pos
    have hexp := (hτ (by rw [Real.dist_eq, sub_zero]; exact harg_abs)).le
    simpa [Real.dist_eq, y] using hexp
  exact (abs_mul_three_sub_one_le hδ_pos.le hδ_le_quarter hst_ratio_bd hg_close hexp_close).trans
    h7δ_le

private lemma tendsto_tail_secondMomentTerm :
    Tendsto
      (fun m : ℕ ↦
        (∑ k ∈ feasibleRegion m \ Asymptotics.natLatticeBox (2 * m) zHat (laplaceRadius m),
          secondMomentTerm m k) /
          Real.exp (((2 * m : ℕ) : ℝ) * exponentF zHat))
      atTop (𝓝 0) := by
  obtain ⟨K_poly, hK_pos, hK_ub⟩ := exists_poly_bound_secondMomentTerm
  obtain ⟨c, hc_pos, hc_ub⟩ := exists_pos_exponentF_le_sub_sq
  have h2m : Tendsto (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun m hm ↦ by omega⟩)
  have h2m_15 : Tendsto (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ) ^ (1 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp h2m
  have hdecay :
      Tendsto
        (fun m : ℕ ↦
          (K_poly * 2000) * (((2 * m : ℕ) : ℝ) ^ (1 / 5 : ℝ)) ^ (55 : ℝ) *
            Real.exp (-c * (((2 * m : ℕ) : ℝ) ^ (1 / 5 : ℝ))))
        atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 55 c hc_pos).comp h2m_15
    simpa [Function.comp_def, mul_assoc] using h0.const_mul (K_poly * 2000)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay
    (Eventually.of_forall fun m ↦
      div_nonneg (Finset.sum_nonneg fun k _ ↦ secondMomentTerm_nonneg m k) (Real.exp_pos _).le) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have h2m_ne : 2 * m ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_nn : 0 ≤ laplaceRadius m := Real.rpow_nonneg hn_pos.le _
  have hterm_bd : ∀ k ∈ feasibleRegion m \ Asymptotics.natLatticeBox (2 * m) zHat (laplaceRadius m),
      secondMomentTerm m k / Real.exp (((2 * m : ℕ) : ℝ) * exponentF zHat) ≤
        (K_poly * 2000) * ((2 * m : ℕ) : ℝ) ^ 2 *
          Real.exp (-c * ((2 * m : ℕ) : ℝ) ^ (1 / 5 : ℝ)) := by
    intro k hk
    rw [Finset.mem_sdiff] at hk
    obtain ⟨hk_feas, hk_not_box⟩ := hk
    rw [Asymptotics.mem_natLatticeBox_iff h2m_ne, not_and_or] at hk_not_box
    have hnot_all : ¬ ∀ i : Fin 9, |(k i : ℝ) / ((2 * m : ℕ) : ℝ) - zHat i| ≤ laplaceRadius m :=
      hk_not_box.resolve_left (not_not.mpr hR_nn)
    push Not at hnot_all
    obtain ⟨i₀, hi₀⟩ := hnot_all
    have hsq_ge : (laplaceRadius m) ^ 2 ≤ ∑ i : Fin 9, (scaledConfig m k i - zHat i) ^ 2 := by
      have hsingle : (scaledConfig m k i₀ - zHat i₀) ^ 2 ≤
          ∑ i : Fin 9, (scaledConfig m k i - zHat i) ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin 9 ↦ (scaledConfig m k i - zHat i) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
      have habs_lt : laplaceRadius m < |scaledConfig m k i₀ - zHat i₀| := by
        simpa [scaledConfig_def] using hi₀
      have hsq_lt : (laplaceRadius m) ^ 2 ≤ (scaledConfig m k i₀ - zHat i₀) ^ 2 := by
        rw [← sq_abs (scaledConfig m k i₀ - zHat i₀)]
        exact pow_le_pow_left₀ hR_nn habs_lt.le 2
      exact hsq_lt.trans hsingle
    have hf_ub := hc_ub (scaledConfig m k)
      (scaledConfig_mem_polytopeJ hm (mem_feasibleRegion.mp hk_feas))
    have hexp_ub :
        Real.exp (((2 * m : ℕ) : ℝ) * exponentF (scaledConfig m k)) /
          Real.exp (((2 * m : ℕ) : ℝ) * exponentF zHat) ≤
        Real.exp (-c * ((2 * m : ℕ) : ℝ) ^ (1 / 5 : ℝ)) := by
      rw [← Real.exp_sub, Real.exp_le_exp]
      have hnR2 : ((2 * m : ℕ) : ℝ) * (laplaceRadius m) ^ 2 = ((2 * m : ℕ) : ℝ) ^ (1 / 5 : ℝ) := by
        dsimp only [laplaceRadius]
        rw [← Real.rpow_natCast (((2 * m : ℕ) : ℝ) ^ (-(2 / 5 : ℝ))) 2,
          ← Real.rpow_mul hn_pos.le,
          show (1 / 5 : ℝ) = 1 + (-(2 / 5 : ℝ) * (2 : ℕ)) by norm_num,
          Real.rpow_add hn_pos, Real.rpow_one]
      have h1 : c * ((laplaceRadius m) ^ 2) ≤ c * ∑ i : Fin 9, (scaledConfig m k i - zHat i) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_ge hc_pos.le
      have h2 : ((2 * m : ℕ) : ℝ) * (exponentF (scaledConfig m k) - exponentF zHat) ≤
          ((2 * m : ℕ) : ℝ) * (-c * (laplaceRadius m) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
      calc ((2 * m : ℕ) : ℝ) * exponentF (scaledConfig m k) -
              ((2 * m : ℕ) : ℝ) * exponentF zHat
          = ((2 * m : ℕ) : ℝ) * (exponentF (scaledConfig m k) - exponentF zHat) := by ring
        _ ≤ ((2 * m : ℕ) : ℝ) * (-c * (laplaceRadius m) ^ 2) := h2
        _ = -c * (((2 * m : ℕ) : ℝ) * (laplaceRadius m) ^ 2) := by ring
        _ = -c * ((2 * m : ℕ) : ℝ) ^ (1 / 5 : ℝ) := by rw [hnR2]
    calc
      secondMomentTerm m k / Real.exp (((2 * m : ℕ) : ℝ) * exponentF zHat)
        ≤ (K_poly * (((2 * m : ℕ) : ℝ) ^ 2) *
            Real.exp (((2 * m : ℕ) : ℝ) * exponentF (scaledConfig m k))) /
            Real.exp (((2 * m : ℕ) : ℝ) * exponentF zHat) :=
          div_le_div_of_nonneg_right (hK_ub hm k hk_feas) (Real.exp_pos _).le
      _ = K_poly * (((2 * m : ℕ) : ℝ) ^ 2) *
            (Real.exp (((2 * m : ℕ) : ℝ) * exponentF (scaledConfig m k)) /
              Real.exp (((2 * m : ℕ) : ℝ) * exponentF zHat)) := by ring
      _ ≤ (K_poly * 2000) * ((2 * m : ℕ) : ℝ) ^ 2 *
            Real.exp (-c * ((2 * m : ℕ) : ℝ) ^ (1 / 5 : ℝ)) := by
          have h1 : K_poly * (((2 * m : ℕ) : ℝ) ^ 2) ≤ (K_poly * 2000) * ((2 * m : ℕ) : ℝ) ^ 2 := by
            nlinarith
          exact mul_le_mul h1 hexp_ub (by positivity) (by positivity)
  have hcard_le :
      (#(feasibleRegion m \ Asymptotics.natLatticeBox (2 * m) zHat (laplaceRadius m)) : ℝ) ≤
        ((2 * m : ℕ) : ℝ) ^ 9 := by
    have hsub : feasibleRegion m \ Asymptotics.natLatticeBox (2 * m) zHat (laplaceRadius m) ⊆
        Fintype.piFinset fun _ : Fin 9 ↦ Finset.range (m + 1) :=
      Finset.sdiff_subset.trans (Finset.filter_subset _ _)
    have hc : #(feasibleRegion m \ Asymptotics.natLatticeBox (2 * m) zHat (laplaceRadius m)) ≤
        (m + 1) ^ 9 := by
      simpa [Fintype.card_piFinset] using Finset.card_le_card hsub
    have hcR :
        (#(feasibleRegion m \ Asymptotics.natLatticeBox (2 * m) zHat (laplaceRadius m)) : ℝ) ≤
          ((m : ℝ) + 1) ^ 9 := by exact_mod_cast hc
    have hm_le : (m : ℝ) + 1 ≤ ((2 * m : ℕ) : ℝ) := by
      have : m + 1 ≤ 2 * m := by omega
      exact_mod_cast this
    exact hcR.trans (pow_le_pow_left₀ (by positivity) hm_le 9)
  rw [Finset.sum_div]
  calc
    ∑ k ∈ feasibleRegion m \ Asymptotics.natLatticeBox (2 * m) zHat (laplaceRadius m),
        secondMomentTerm m k / Real.exp (((2 * m : ℕ) : ℝ) * exponentF zHat)
      ≤ ∑ _k ∈ feasibleRegion m \ Asymptotics.natLatticeBox (2 * m) zHat (laplaceRadius m),
          (K_poly * 2000) * ((2 * m : ℕ) : ℝ) ^ 2 *
            Real.exp (-c * ((2 * m : ℕ) : ℝ) ^ (1 / 5 : ℝ)) :=
        Finset.sum_le_sum hterm_bd
    _ = (#(feasibleRegion m \ Asymptotics.natLatticeBox (2 * m) zHat (laplaceRadius m)) : ℝ) *
          ((K_poly * 2000) * ((2 * m : ℕ) : ℝ) ^ 2 *
            Real.exp (-c * ((2 * m : ℕ) : ℝ) ^ (1 / 5 : ℝ))) := by simp
    _ ≤ (((2 * m : ℕ) : ℝ) ^ 9) *
          ((K_poly * 2000) * ((2 * m : ℕ) : ℝ) ^ 2 *
            Real.exp (-c * ((2 * m : ℕ) : ℝ) ^ (1 / 5 : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = (K_poly * 2000) * (((2 * m : ℕ) : ℝ) ^ (1 / 5 : ℝ)) ^ (55 : ℝ) *
          Real.exp (-c * (((2 * m : ℕ) : ℝ) ^ (1 / 5 : ℝ))) := by
        have hpow55 : (((2 * m : ℕ) : ℝ) ^ (1 / 5 : ℝ)) ^ (55 : ℝ) = ((2 * m : ℕ) : ℝ) ^ 11 := by
          rw [← Real.rpow_mul hn_pos.le,
            show (1 / 5 : ℝ) * 55 = (11 : ℕ) by norm_num, Real.rpow_natCast]
        rw [hpow55]
        ring

/-! ### 3. Second-Moment Asymptotic and Ratio Limit $9/7$ -/

private lemma laplace_constant_eq :
    prefactorG0 zHat * (2 * Real.pi) ^ ((9 : ℝ) / 2) / Real.sqrt negHessianB.det = 81 / 7 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdet_pos : 0 < negHessianB.det := by rw [det_negHessianB]; positivity
  have hsq : (prefactorG0 zHat * (2 * Real.pi) ^ ((9 : ℝ) / 2) / Real.sqrt negHessianB.det) ^ 2 =
      (81 / 7 : ℝ) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hdet_pos.le, ← Real.rpow_natCast ((2 * Real.pi) ^ _),
      ← Real.rpow_mul (by positivity),
      show ((9 : ℝ) / 2) * (2 : ℕ) = (9 : ℕ) by norm_num, Real.rpow_natCast,
      prefactorG0_zHat, det_negHessianB, div_pow, mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ 39 * 3 ^ 16 / 7 ^ 6 / (2 * Real.pi) ^ 9)]
    field_simp [hpi.ne']
    ring
  have heq := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (by have := prefactorG0_zHat_pos; positivity),
    Real.sqrt_sq (by norm_num)] at heq

/-- **Second-moment asymptotic (Equation `(9)` of `arXiv:2210.12103`)**:
$$\frac{\mathbb{E}[Y(2m)^2]}{(81 / 8)^{2m}} \xrightarrow[m \to \infty]{} \frac{81}{7}.$$ -/
theorem tendsto_integral_sq_validOrientationCount_div :
    Tendsto
      (fun m : ℕ ↦
        (∫ σ, ((validOrientationCount (2 * m) σ : ℝ) ^ 2) ∂(nineConfigMeasure (2 * m))) /
          ((81 / 8 : ℝ) ^ (2 * m)))
      atTop (𝓝 (81 / 7)) := by
  have hzHat_pos : ∀ i : Fin 9, 0 < zHat i := by
    rintro ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | k, hk⟩ <;>
      [norm_num [zHat_apply]; norm_num [zHat_apply]; norm_num [zHat_apply];
       norm_num [zHat_apply]; norm_num [zHat_apply]; norm_num [zHat_apply];
       norm_num [zHat_apply]; norm_num [zHat_apply]; norm_num [zHat_apply]; omega]
  have h2m_top : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun m hm ↦ by omega⟩
  have hR_1000 : ∀ᶠ m : ℕ in atTop, laplaceRadius m ≤ 1 / 1000 :=
    tendsto_laplaceRadius_zero.eventually (Iic_mem_nhds (by norm_num))
  have hsub : ∀ᶠ m : ℕ in atTop,
      Asymptotics.natLatticeBox (2 * m) zHat (laplaceRadius m) ⊆ feasibleRegion m := by
    filter_upwards [eventually_ge_atTop 1, hR_1000] with m hm hR k hk
    exact mem_feasibleRegion_of_mem_natLatticeBox hm hR hk
  have hlocal : ∀ᶠ m : ℕ in atTop,
      ∀ k ∈ Asymptotics.natLatticeBox (2 * m) zHat (laplaceRadius m),
        secondMomentTerm m k =
          (1 + localLaplaceErr m k) * prefactorG0 zHat * ((2 * m : ℕ) : ℝ) ^ (-(9 : ℝ) / 2) *
            Real.exp (((2 * m : ℕ) : ℝ) * exponentF zHat -
              ((2 * m : ℕ) : ℝ) / 2 *
                dotProduct (fun i ↦ (k i : ℝ) / ((2 * m : ℕ) : ℝ) - zHat i)
                  (negHessianB.mulVec (fun i ↦ (k i : ℝ) / ((2 * m : ℕ) : ℝ) - zHat i))) := by
    filter_upwards [eventually_ge_atTop 1, hR_1000] with m hm hR k hk
    exact localLaplaceErr_spec hm hk hR
  have hlap := Asymptotics.tendsto_discrete_laplace_sum_comp
    negHessianB_posDef h2m_top hzHat_pos tendsto_laplaceRadius_zero
    tendsto_sqrt_mul_laplaceRadius hsub hlocal eventually_localLaplaceErr_le
    tendsto_tail_secondMomentTerm
  have hlap' : Tendsto
      (fun m : ℕ ↦
        (∑ k ∈ feasibleRegion m, secondMomentTerm m k) /
          Real.exp (((2 * m : ℕ) : ℝ) * exponentF zHat))
      atTop (𝓝 (81 / 7)) := by
    simpa [laplace_constant_eq] using hlap
  refine hlap'.congr fun m ↦ ?_
  rw [integral_sq_validOrientationCount_even]
  have hexp_eq : Real.exp (((2 * m : ℕ) : ℝ) * exponentF zHat) = (81 / 8 : ℝ) ^ (2 * m) := by
    rw [exponentF_zHat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  simp only [secondMomentTerm, hexp_eq]
  rw [← Finset.sum_div]

/-- **Second-moment ratio limit**:
$$\frac{\mathbb{E}[Y(2m)^2]}{\mathbb{E}[Y(2m)]^2} \xrightarrow[m \to \infty]{} \frac{9}{7}.$$ -/
theorem tendsto_second_moment_ratio :
    Tendsto
      (fun m : ℕ ↦
        (∫ σ, ((validOrientationCount (2 * m) σ : ℝ) ^ 2) ∂(nineConfigMeasure (2 * m))) /
          (∫ σ, (validOrientationCount (2 * m) σ : ℝ) ∂(nineConfigMeasure (2 * m))) ^ 2)
      atTop (𝓝 (9 / 7)) := by
  have h1 := tendsto_integral_validOrientationCount_div.pow 2
  have h2 := tendsto_integral_sq_validOrientationCount_div
  have hquot := h2.div h1 (by norm_num : (1 : ℝ) ^ 2 ≠ 0)
  rw [show (81 / 7 : ℝ) / (1 ^ 2) = 9 * (9 / 7 : ℝ) by norm_num] at hquot
  have hmul := hquot.const_mul (1 / 9 : ℝ)
  rw [show (1 / 9 : ℝ) * (9 * (9 / 7 : ℝ)) = 9 / 7 by norm_num] at hmul
  refine hmul.congr fun m ↦ ?_
  dsimp only [Function.comp_apply, Pi.div_apply, Pi.pow_apply]
  have hE_ne : (∫ σ, (validOrientationCount (2 * m) σ : ℝ) ∂(nineConfigMeasure (2 * m))) ≠ 0 :=
    (integral_validOrientationCount_pos m).ne'
  have hpow_ne : (81 / 8 : ℝ) ^ m ≠ 0 := by positivity
  have hpow2m : (81 / 8 : ℝ) ^ (2 * m) = ((81 / 8 : ℝ) ^ m) ^ 2 := by
    rw [pow_mul', sq]
  rw [hpow2m]
  field_simp [hE_ne, hpow_ne]
  ring

end Papers.arxiv_2210_12103
